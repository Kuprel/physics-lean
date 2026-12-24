import math.DiracPackets
import math.ShellMeasure

/-!
# Continuum one-particle equations

The measure can be any Borel measure finite on compact pieces of the
positive mass shell. A continuous compactly supported amplitude suffices
for the classical equations. We differentiate the Bochner integral in
norm. The spinor calculation uses the same Clifford matrices as the
finite-packet calculation.
-/

namespace Theory.ContinuumWave

open MeasureTheory Wigner ParticleWaves DiracPackets QuantumField Complex Filter Matrix
open Soft (gam slash)
noncomputable section

variable {m : ℝ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {a : Shell m → V}

structure Regular (a : Shell m → V) : Prop where
  cont : Continuous a
  support : HasCompactSupport a

def mult (i : Fin 4) (a : Shell m → V) (q : Shell m) : V :=
  ((q.momentum i : ℂ) * I) • a q

theorem momentum (i : Fin 4) : Continuous (fun q : Shell m => q.momentum i) :=
  (continuous_apply i).comp BorelFrames.continuous_momentum

theorem cont_plane (x : Event) : Continuous (fun q : Shell m => plane q x) := by
  unfold plane shellWave phase
  have h := @momentum m
  fun_prop

theorem Regular.multiplier (h : Regular a) (i : Fin 4) : Regular (mult i a) :=
  ⟨(((Complex.continuous_ofReal.comp (momentum i)).mul continuous_const).smul h.cont),
    HasCompactSupport.smul_left (f := fun q : Shell m => (q.momentum i : ℂ) * I) h.support⟩

variable (μ : Measure (Shell m)) [IsFiniteMeasureOnCompacts μ]

def field (a : Shell m → V) (x : Event) : V := ∫ q, plane q x • a q ∂μ

theorem integrable (h : Regular a) (x : Event) :
    Integrable (fun q => plane q x • a q) μ :=
  ((cont_plane x).smul h.cont).integrable_of_hasCompactSupport
    (HasCompactSupport.smul_left (f := fun q => plane q x) h.support)

theorem derivative (h : Regular a) (i : Fin 4) (x : Event) :
    HasDerivAt (fun s => field μ a (line x i s)) (field μ (mult i a) x) 0 := by
  have hi := h.multiplier i
  have d := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun s q => plane q (line x i s) • a q)
    (F' := fun s q => plane q (line x i s) • mult i a q)
    (bound := fun q => ‖mult i a q‖)
    (s := Set.univ) (x₀ := 0) univ_mem
    (Eventually.of_forall fun s => (integrable μ h (line x i s)).1)
    (integrable μ h _) (integrable μ hi _).1
    (Eventually.of_forall fun q s _ => by simp [plane, shellWave, norm_smul, norm_phase])
    (hi.cont.integrable_of_hasCompactSupport hi.support).norm
    (Eventually.of_forall fun q s _ => by
      simp_rw [along]
      apply (((phase_derivative ((hasDerivAt_id' s).mul_const (q.momentum i))).mul_const
        (plane q x)).smul_const (a q)).congr_deriv
      rw [one_mul, mult, smul_smul]
      congr 1
      ring)
  simpa only [field, line, ite_self, neg_zero, Pi.single_zero, add_zero] using d.2

theorem grad_field (h : Regular a) (i : Fin 4) :
    grad i (field μ a) = field μ (mult i a) :=
  funext fun x => (derivative μ h i x).deriv

theorem kg (h : Regular a) : KG m (field μ a) := by
  intro x
  have dd (i) : grad i (grad i (field μ a)) = field μ (mult i (mult i a)) := by
    rw [grad_field μ h, grad_field μ (h.multiplier i)]
  have hi (i) := integrable μ ((h.multiplier i).multiplier i) x
  simp only [dd, field]
  erw [← integral_smul, ← integral_add (hi 1) (hi 2),
    ← integral_add ((hi 1).fun_add (hi 2)) (hi 3),
    ← integral_sub (((hi 1).fun_add (hi 2)).fun_add (hi 3)) ((integrable μ h x).smul ((m : ℂ) ^ 2))]
  apply integral_congr_ae
  filter_upwards with q
  have sq (i) : mult i (mult i a) q = (-((q.momentum i : ℂ) ^ 2)) • a q := by
    rw [mult, mult, smul_smul, ← pow_two, mul_pow, I_sq, mul_neg_one]
  have he := congrArg (fun r : ℝ => (r : ℂ)) (dispersion q)
  push_cast at he
  simp only [sq, he, Pi.smul_apply]
  module

/-- The field of a regular positive-branch amplitude solves the Dirac equation. The positive branch
is the range of the Clifford factor, as proved by `DiracPackets.all_polarizations`. -/
theorem dirac {u : Shell m → Spinor} (h : Regular u)
    (hu : ∀ q, ∃ b, polarize q b = u q) : Dirac m (field μ u) := by
  intro x
  let T (i : Fin 4) : Spinor →L[ℂ] Spinor := (gam i).toLin'.toContinuousLinearMap
  have hi (i) := integrable μ (h.multiplier i) x
  simp_rw [grad_field μ h, field]
  change (∑ i, T i (∫ q, plane q x • mult i u q ∂μ)) = _
  have pass (i) := (T i).integral_comp_comm (hi i)
  simp_rw [← pass]
  rw [← integral_finsetSum _ (fun i _ => (T i).integrable_comp (hi i)), ← integral_smul]
  apply integral_congr_ae
  filter_upwards with q
  calc
    _ = (plane q x * I) • (slash gam q.momentum *ᵥ u q) := by
      rw [slash, sum_mulVec, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change gam i *ᵥ (plane q x • mult i u q) = _
      rw [QED.real_smul_matrix, smul_mulVec, mult, mulVec_smul, mulVec_smul]
      module
    _ = _ := by
      rw [(all_polarizations q (u q)).1 (hu q)]
      simp only [smul_smul]
      congr 1
      linear_combination (plane q x * m) * I_mul_I

end
end Theory.ContinuumWave
