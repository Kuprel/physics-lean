import math.WilsonLevel
/-!
# From the norms of the values to the norms of matrix functions

The norm of level n of a matrix function F is the norm in L^p of the function x ↦ level n (F x), with p = 2^(n+1). So a
bound for single matrices, which holds at each point, gives a bound for functions (`Fine.of_small`). In the other direction
each bound of a function is a bound in L^p for the norms of its values (`Fine.small`). The products of functions with real
values lose one level, as for matrices (`Small.mul_level`).

For level 0 the norm is the Frobenius norm in L² divided by √N (`Fine.frobenius`).
-/

set_option autoImplicit false

namespace Theory.WilsonLevel

open Finset MeasureTheory Theory.TraceNorm Theory.TraceMatrix Theory.WilsonSize
open scoped Matrix BigOperators

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {f g : Ω → ℝ} {A B : ℝ}

theorem exponent_pos (n : ℕ) : 1 ≤ 2^(n+1) := Nat.one_le_two_pow

/-- **Products** of functions with real values. -/
theorem _root_.Theory.WilsonSize.Small.mul_level (h : Small μ (2^(n+2)) f A) (k : Small μ (2^(n+2)) g B) :
    Small μ (2^(n+1)) (fun x => f x * g x) (A * B) :=
  Small.mul (q := 2^(n+1)) (by rwa [← pow_succ']) (by rwa [← pow_succ'])

theorem _root_.Theory.WilsonSize.Small.sq_level (h : Small μ (2^(n+2)) f A) :
    Small μ (2^(n+1)) (fun x => f x^2) (A^2) := by
  have k := h.mul_level h
  rw [← sq] at k
  exact k.of_eq fun x => sq _

theorem _root_.Theory.WilsonSize.Small.lower_level [IsProbabilityMeasure μ] {m : ℕ} (h : Small μ (2^(n+1)) f A)
    (k : m ≤ n) : Small μ (2^(m+1)) f A :=
  h.lower (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ k))

end

section
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {N : Type} [Fintype N] [DecidableEq N] [Nonempty N] {n : ℕ}
  {F : Ω → Matrix N N ℂ} {f : Ω → ℝ} {A : ℝ}

theorem size_nonneg (n : ℕ) (c : Continuous F) : 0 ≤ size μ n F := by
  rw [show size μ n F = _ from size_eq n ⟨F,c⟩]
  exact Trace.norm_nonneg _ _ _

/-- The norms of the values of a function. -/
theorem _root_.Theory.TraceMatrix.Fine.small (h : Fine μ n F A) :
    Small μ (2^(n+1)) (fun x => level n (F x)) A := by
  have c := level_cont n h.cont
  refine (Small.iff_integral (exponent_pos n)).mpr ⟨h.nonneg,(cont_int μ c).aestronglyMeasurable,
    cont_int μ (c.norm.pow _),?_⟩
  simp only [Real.norm_of_nonneg (level_nonneg n _)]
  rw [← size_pow n h.cont]
  exact pow_le_pow_left₀ (size_nonneg n h.cont) h.le _

/-- **A bound for the norms of the values is a bound for the function.** -/
theorem _root_.Theory.TraceMatrix.Fine.of_small (cF : Continuous F) (h : Small μ (2^(n+1)) f A)
    (k : ∀ x, level n (F x) ≤ f x) : Fine μ n F A := by
  obtain ⟨A0,_,i,b⟩ := (Small.iff_integral (exponent_pos n)).mp h
  refine ⟨A0,cF,Trace.norm_le_of_pow (n := n) A0 ?_⟩
  rw [size_pow n cF]
  refine (integral_mono (cont_int μ ((level_cont n cF).pow _)) i fun x => ?_).trans b
  exact pow_le_pow_left₀ (level_nonneg n _) ((k x).trans (le_abs_self _)) _

theorem fine_iff_small (cF : Continuous F) : Fine μ n F A ↔ Small μ (2^(n+1)) (fun x => level n (F x)) A :=
  ⟨Fine.small,fun h => Fine.of_small cF h fun _ => le_rfl⟩

/-- Two functions whose values have the same norms. -/
theorem _root_.Theory.TraceMatrix.Fine.of_level_eq {H : Ω → Matrix N N ℂ} (h : Fine μ n H A) (cF : Continuous F)
    (k : ∀ x, level n (F x) = level n (H x)) : Fine μ n F A := h.of_level cF fun x => (k x).le

/-- A function whose values have a norm of at most A. -/
theorem _root_.Theory.TraceMatrix.Fine.of_values (cF : Continuous F) (A0 : 0 ≤ A) (k : ∀ x, level n (F x) ≤ A) :
    Fine μ n F A :=
  Fine.of_small cF (Small.bounded A0 aestronglyMeasurable_const fun _ => (Real.norm_of_nonneg A0).le) k

end

section
open scoped Matrix.Norms.Frobenius
variable {N : Type} [Fintype N] [DecidableEq N] [Nonempty N]

/-- The norm of level 0 is the Frobenius norm divided by √N. -/
theorem frobenius_level (M : Matrix N N ℂ) : ‖M‖ = √(Fintype.card N) * level 0 M := by
  have c : (0:ℝ) < Fintype.card N := Nat.cast_pos.mpr Fintype.card_pos
  have e : ‖M‖^2 = (Mᴴ * M).trace.re := by
    rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    norm_cast
  have k : level 0 M = √((Mᴴ * M).trace.re / Fintype.card N) := rfl
  rw [k,← Real.sqrt_mul c.le,mul_div_cancel₀ _ c.ne',← e,Real.sqrt_sq (norm_nonneg _)]

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The bound of level 0 in the Frobenius norm.** -/
theorem _root_.Theory.TraceMatrix.Fine.frobenius {F : Ω → Matrix N N ℂ} {A : ℝ} (h : Fine μ 0 F A) :
    Small μ 2 F (√(Fintype.card N) * A) :=
  ((Fine.small h).const_mul (Real.sqrt_nonneg _)).of_le (cont_int μ h.cont).aestronglyMeasurable
    fun x => (frobenius_level (F x)).le

end
end Theory.WilsonLevel
