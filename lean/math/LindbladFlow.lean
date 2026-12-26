import math.LindbladSplit

/-!
# From a Lindblad generator to the channel semigroup

Each short step has an explicit Kraus representation after an O(t²)
correction. The product formula keeps complete positivity in the limit.
Trace preservation follows separately by differentiating the exponential.
-/

namespace Theory.Lindblad
noncomputable section
open Matrix QuantumChannels QuantumCode Choi Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius ComplexOrder
universe u
variable {n : Type u} [Fintype n] [DecidableEq n]

theorem cp_pow {F : Op n} (h : CP F.toLinearMap) (k : ℕ) : CP (F^k).toLinearMap := by
  induction k with
  | zero => rw [pow_zero];exact cp_one
  | succ k ih =>
    rw [pow_succ']
    intro r _ X hx
    exact h r _ (ih r X hx)

omit [DecidableEq n] [Fintype n] in
theorem cp_sum {f g : Choi.Map n n} (hf : CP f) (hg : CP g) {t : ℝ} (ht : 0 ≤ t) :
    CP (f + t • g) :=
  fun r _ X hx => (hf r X hx).add ((hg r X hx).smul ht)

def jump (K : Mat n) : Op n := (operation (fun _ : Unit => K)).toContinuousLinearMap

def step (L : Op n) (K : Mat n) (t : ℝ) : Op n :=
  1 + t • L + t^2 • jump K

theorem step_rate (L : Op n) (K : Mat n) :
    HasDerivAt (step L K) L 0 := by
  have d := hasDerivAt_id' (0:ℝ)
  exact (((d.smul_const L).const_add (1:Op n)).add ((d.pow 2).smul_const (jump K))).congr_deriv (by simp)

theorem cp_step {L : Op n} {K : Mat n} {d : ℕ} {V : Fin d → Mat n}
    (h : ∀ X, L X = evolve V X + (K*X + X*Kᴴ)) {t : ℝ} (ht : 0 ≤ t) :
    CP (step L K t).toLinearMap := by
  have e : (step L K t).toLinearMap = operation (fun _ : Unit => 1 + t • K) + t • operation V := by
    apply LinearMap.ext
    intro X
    change X + t • L X + t^2 • evolve (fun _ : Unit => K) X =
      evolve (fun _ : Unit => 1 + t • K) X + t • evolve V X
    rw [h]
    simp only [evolve,Fintype.sum_unique,conjTranspose_add,conjTranspose_one,conjTranspose_smul,
      star_trivial,add_mul,mul_add,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul]
    module
  rw [e]
  exact cp_sum (kraus_positive _) (kraus_positive _) ht

theorem GKSL.cp {L : Op n} (h : GKSL L) {t : ℝ} (ht : 0 ≤ t) :
    CP (exp (t • L)).toLinearMap := by
  obtain ⟨d,H,V,hh,hv⟩ := h
  let K := effective H V
  have hs : step L K 0 = 1 := by simp [step]
  have hp := Dynamics.product hs (step_rate L K) t
  apply cp_closed.mem_of_tendsto hp
  filter_upwards with k
  exact cp_pow (cp_step (fun X => (hv X).trans (standard hh V X)) (by positivity)) k


end
end Theory.Lindblad

/-! ## Trace balance and the two directions of the finite-dimensional theorem -/
namespace Theory.Lindblad
noncomputable section
open Matrix QuantumChannels QuantumCode Choi Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius ComplexOrder
universe u
variable {n : Type u} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem GKSL.traceless {L : Op n} (h : GKSL L) (X : Mat n) : (L X).trace = 0 := by
  obtain ⟨d,H,V,_,he⟩ := h
  rw [he,rhs,trace_sub,trace_add,trace_smul,trace_smul,trace_sub,trace_add,trace_evolve,
    trace_mul_comm X H,trace_mul_comm X (loss V)]
  simp only [smul_eq_mul]
  ring

theorem GKSL.tp {L : Op n} (h : GKSL L) (X : Mat n) (t : ℝ) :
    (exp (t • L) X).trace = X.trace := by
  let a : Op n →ₗ[ℝ] ℂ :=
    { toFun := fun f => (f X).trace
      map_add' := fun _ _ => trace_add _ _
      map_smul' := fun r f => trace_smul r (f X) }
  let f (s : ℝ) := a (exp (s • L))
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    have d := a.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_smul_const' L s)
    exact d.congr_deriv (h.traceless (exp (s • L) X))
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [f,zero_smul,exp_zero] using! he

theorem characterization [Nonempty n] (L : Op n) : ExponentialChannels L ↔ GKSL L :=
  ⟨necessity,fun h _ ht => ⟨h.cp ht,fun X => h.tp X _⟩⟩

structure Semigroup (f : ℝ → Op n) : Prop where
  continuous : ContinuousOn f (Set.Ici 0)
  initial : f 0 = 1
  add : ∀ s t, 0 ≤ s → 0 ≤ t → f (s+t) = f s * f t
  channel : ∀ t, 0 ≤ t → IsChannel (f t).toLinearMap

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
theorem exponential (L : Op n) (h : GKSL L) : Semigroup (fun t : ℝ => exp (t • L)) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Op n)
  refine ⟨(exp_continuous.comp (continuous_id.smul continuous_const)).continuousOn,
    by simp,?_,fun _ ht => ⟨h.cp ht,fun X => h.tp X _⟩⟩
  intro s t _ _
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl L).smul_left s).smul_right t)

theorem generator [Nonempty n] {f : ℝ → Op n} (h : Semigroup f) :
    ∃ L, GKSL L ∧ ∀ t, 0 ≤ t → f t = exp (t • L) := by
  obtain ⟨L,he⟩ := Dynamics.generator f h.continuous h.initial h.add
  exact ⟨L,necessity (fun t ht => by rw [← he t ht]; exact h.channel _ ht),he⟩


end
end Theory.Lindblad
