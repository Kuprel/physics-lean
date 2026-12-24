import math.HistoryReadings
import math.FieldPulses

/-!
# Component readings on the reconstructed laboratory domain

A free spinor index contributes one weight. Extra contracted indices
occur in pairs. Reversal permutes the index list. The finite frequency
balls measure second moments before the integration over all momenta.
-/
namespace Theory
noncomputable section
open Filter Topology MeasureTheory LaboratoryLimit LocalVacuum
  HistoryReadings LorentzSpectrum ObserverSpectrum
open scoped ComplexConjugate

variable {A ι F E : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [AddCommGroup F] [Module ℂ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Lab A ι F} {n : ℕ}

namespace ComponentReadings

structure Panel (ι F E : Type*) [AddCommGroup F] [Module ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) where
  adj : ι → ι
  reverse : F → F
  free : ι → Fin n → Bool
  pairs : ι → List (Bool × Bool)
  μ : ι → Measure Four
  state : ι → (Four → ℝ) → E
  boost : ι → ℝ → E →ₗ[ℝ] E
  fourier : F →ₗ[ℂ] Four → ℂ

variable (P : Panel ι F E n)

def indices (i : ι) := List.ofFn (P.free i) ++ (P.pairs i).flatMap (fun p => [p.1,p.2])
def up (i : ι) := (indices P i).count true
def down (i : ι) := (indices P i).count false

theorem count (l : List Bool) : l.count true + l.count false = l.length := by
  induction l with
  | nil => simp
  | cons a l ih => cases a <;> simp <;> omega

theorem pairs (l : List (Bool × Bool)) :
    (l.flatMap (fun p => [p.1,p.2])).length = 2*l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; omega

theorem rank (i) : ∃ k, up P i + down P i = n + 2*k := by
  exact ⟨(P.pairs i).length,by rw [up,down,count,indices,List.length_append,List.length_ofFn,pairs]⟩

/-- If one test gives a nonzero response, all tests have finite bin integrals.
For a vector in the kernel, apply the parallelogram law with the active
test added and subtracted. Both new responses are nonzero. -/
theorem bins_of_active {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {μ : Measure X} {B : ℕ → Set X} (increasing : Monotone B)
    (T : F →ₗ[ℂ] X → ℂ) (Q : F →ₗ[ℂ] H)
    (read : ∀ f, Tendsto (fun k => ∫ p in B k, ‖T f p‖^2 ∂μ) atTop (𝓝 (‖Q f‖^2)))
    (active : ∃ v, Q v ≠ 0) (f : F) (k : ℕ) :
    IntegrableOn (fun p => ‖T f p‖^2) (B k) μ := by
  have valid (g) (hg : Q g ≠ 0) : Integrable (fun p => ‖T g p‖^2) (μ.restrict (B k)) :=
    integrableOn_of_limit_ne_zero increasing (read g) (pow_ne_zero _ (norm_ne_zero_iff.mpr hg)) k
  by_cases h : Q f = 0
  · obtain ⟨v,hv⟩ := active
    have plus := valid (v+f) (by simpa [map_add,h] using hv)
    have minus := valid (v-f) (by simpa [map_sub,h] using hv)
    apply (((plus.add minus).div_const 2).sub (valid v hv)).congr
    filter_upwards with p
    change (‖T (v+f) p‖^2 + ‖T (v-f) p‖^2) / 2 - ‖T v p‖^2 = ‖T f p‖^2
    rw [map_add,map_sub,Pi.add_apply,Pi.sub_apply,parallelogram_law_with_norm ℂ]
    ring
  exact valid f h

end ComponentReadings

open ComponentReadings (up down indices)

namespace ComponentReadings
variable {P : Panel ι F E n} {z : State A}
  {J : Type*} {s : J → Set ℝ} {vac : ℝ} {prep : ι → ℝ → ℕ → ℝ → Prop}

/-- The Gaussian of the Euclidean length. The norm of a pair of reals
in Mathlib is the larger absolute value, so the squares are written out. -/
def transverse : SpacetimeFields.Profile where
  w x := (Real.exp (-(x.1^2+x.2^2)) : ℝ)
  continuous := by fun_prop
  bound x := by
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  normalized := by simp

theorem product (x : SpectralBoost.Mom) (a b : ℂ) :
    inner ℂ ((Real.exp (-(x.1^2+x.2^2)/2) : ℝ) * a) ((Real.exp (-(x.1^2+x.2^2)/2) : ℝ) * b) =
    transverse.w x * (conj a * b) := by
  have e : Real.exp (-(x.1^2+x.2^2)) =
      Real.exp (-(x.1^2+x.2^2)/2) * Real.exp (-(x.1^2+x.2^2)/2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [RCLike.inner_apply']
  simp only [transverse]
  rw [e,Complex.ofReal_mul,map_mul,Complex.conj_ofReal]
  ring
end ComponentReadings
end
end Theory

namespace Theory.ComponentReadings
open LaboratoryLimit LocalVacuum HistoryReadings
variable {A ι F : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [AddCommGroup F] [Module ℂ F] {L : Lab A ι F} {z : State A}
  (w : HistoryReadings.Presentation L) (T : Translates z (histories w))

include T in
theorem vacuum_motion (t u : ℝ) :
    motion z (histories w) t u z.vacuum = z.vacuum := by
  rw [State.vacuum,shifted z _ T,map_one]
end Theory.ComponentReadings
