import math.ChiralNormalization
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The summed kernel of normalized extremal modes

Start at charge two. The omitted constant and degree-one terms
must be removed before the series can match the scalar spectrum.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate

def radialKernel (N : ℕ) (z : ℂ) :=
  (z/(1-z)^2 + 2*z/(1-z) - Complex.log (1-z) - 4*z)/(16*(N:ℂ)^2)

def component (N : ℕ) (z : ℂ) (j : ℕ) :=
  (scale N (j+2):ℂ) * z^(j+2)

def raw (z : ℂ) (k : ℕ) := (k:ℂ)*z^k + 2*z^k + z^k/k

theorem series_all {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (raw z) (z/(1-z)^2 + 2*(1-z)⁻¹ - Complex.log (1-z)) :=
  ((hasSum_coe_mul_geometric_of_norm_lt_one hz).add
    ((hasSum_geometric_of_norm_lt_one hz).mul_left 2)).add
      (Complex.hasSum_taylorSeries_neg_log hz)

theorem series_tail {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j => raw z (j+2))
      (z/(1-z)^2 + 2*z/(1-z) - Complex.log (1-z) - 4*z) := by
  have a := (hasSum_nat_add_iff' 2).mpr (series_all hz)
  have e : (∑ j ∈ Finset.range 2, raw z j) = 2 + 4*z := by
    norm_num [Finset.sum_range_succ,raw]
    ring
  rw [e] at a
  have h : 1-z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hz)
  have d : z/(1-z)^2 + 2*z/(1-z) - Complex.log (1-z) - 4*z =
      z/(1-z)^2 + 2*(1-z)⁻¹ - Complex.log (1-z) - (2+4*z) := by
    field_simp
    ring
  rw [d]
  exact a

theorem coefficient (N k : ℕ) (h : 0 < k) (z : ℂ) :
    (scale N k:ℂ)^2 * z^k = raw z k / (16*(N:ℂ)^2) := by
  rw [← Complex.ofReal_pow,scale_sq,raw]
  push_cast
  have a : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
  by_cases e : N = 0
  · simp [e]
  have b : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr e
  field_simp
  ring

theorem kernel_series (N : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j => (scale N (j+2):ℂ)^2 * z^(j+2)) (radialKernel N z) := by
  refine ((series_tail hz).div_const (16*(N:ℂ)^2)).congr_fun fun j => ?_
  exact coefficient N (j+2) (by omega) z

theorem two_points (N : ℕ) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    HasSum (fun j => conj (component N z j) * component N w j)
      (radialKernel N (conj z*w)) := by
  have h : ‖conj z*w‖ < 1 := by
    rw [norm_mul,RCLike.norm_conj]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hz hw.le
  apply (kernel_series N h).congr_fun
  intro j
  rw [component,component,map_mul,map_pow,Complex.conj_ofReal,mul_pow]
  ring

end
end Theory.KaluzaKlein
