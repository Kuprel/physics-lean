import math.CylinderKernel
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The separated scalar two-point kernel

The conformal kernel is defined directly as a power of the four-dimensional
propagator. Its series uses the Chebyshev polynomials U on the three-sphere.
The time ratio can be complex in the open disk. Equal and antipodal angular
points are included.
-/
namespace Theory.Cylinder
noncomputable section
set_option autoImplicit false
open Finset
open scoped ComplexConjugate

def zonal (l : ℕ) (t : ℝ) : ℝ := (Polynomial.Chebyshev.U ℝ l).eval t

def propagator (q : ℂ) (t : ℝ) := q / (1 - 2*q*t + q^2)

def twoPoint (d : ℕ) (q : ℂ) (t : ℝ) := propagator q t ^ d

theorem zonal_succ (l : ℕ) (t : ℝ) :
    zonal (l+2) t = 2*t*zonal (l+1) t - zonal l t := by
  have h := congrArg (Polynomial.eval t) (Polynomial.Chebyshev.U_add_two ℝ (l:ℤ))
  simpa only [zonal, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat] using h

theorem zonal_pole (l : ℕ) : zonal l 1 = l+1 := by
  induction l using Nat.twoStepInduction with
  | zero => simp [zonal]
  | one => norm_num [zonal]
  | more l a b =>
    rw [zonal_succ, a, b]
    push_cast
    ring

theorem character_step (l : ℕ) (x y : ℂ) :
    character (l+1) x y = x * character l x y + y^(l+1) := by
  simp only [character, ← Finset.sum_range (fun i => x^i * y^(l+1-i)),
    ← Finset.sum_range (fun i => x^i * y^(l-i))]
  rw [sum_range_succ', mul_sum]
  simp only [pow_zero, one_mul, Nat.sub_zero]
  congr 1
  exact sum_congr rfl fun i _ => by rw [show l+1-(i+1) = l-i by omega, pow_succ']; ring

theorem character_other (l : ℕ) (x y : ℂ) :
    character (l+1) x y = y * character l x y + x^(l+1) := by
  simp only [character, ← Finset.sum_range (fun i => x^i * y^(l+1-i)),
    ← Finset.sum_range (fun i => x^i * y^(l-i))]
  rw [sum_range_succ, mul_sum]
  simp only [Nat.sub_self, pow_zero, mul_one]
  congr 1
  apply sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [show l+1-i = l-i+1 by omega, pow_succ]
  ring

theorem character_rec (l : ℕ) (x y : ℂ) :
    character (l+2) x y = (x+y)*character (l+1) x y - x*y*character l x y := by
  rw [character_step (l+1), pow_succ y (l+1)]
  linear_combination -y * character_step l x y

theorem character_angle {x y q : ℂ} {t : ℝ} (h : x+y = 2*q*t) (k : x*y = q^2) (l : ℕ) :
    character l x y = q^l * (zonal l t:ℂ) := by
  induction l using Nat.twoStepInduction with
  | zero => simp [character, zonal]
  | one =>
    rw [character_step 0]
    simp [character, zonal, ← mul_assoc]
    linear_combination h
  | more l a b =>
    rw [character_rec, h, k, a, b, zonal_succ]
    push_cast
    ring

theorem roots (q : ℂ) {t : ℝ} (ht : |t| ≤ 1) :
    ∃ x y : ℂ, ‖x‖ = ‖q‖ ∧ ‖y‖ = ‖q‖ ∧ x+y = 2*q*t ∧ x*y = q^2 := by
  let z := Complex.exp (↑(Real.arccos t) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h : z + conj z = 2*(t:ℂ) := by
    rw [Complex.add_conj]
    dsimp only [z]
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_arccos (abs_le.mp ht).1 (abs_le.mp ht).2]
    push_cast
    ring
  have k : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  refine ⟨q*z, q*conj z, by rw [norm_mul, hz, mul_one],
    by rw [norm_mul, Complex.norm_conj, hz, mul_one], ?_, ?_⟩
  · rw [← mul_add, h]
    ring
  · rw [mul_mul_mul_comm, k, mul_one, sq]

theorem free_series {q : ℂ} (hq : ‖q‖ < 1) {t : ℝ} (ht : |t| ≤ 1) :
    HasSum (fun l : ℕ => q^(l+1) * (zonal l t:ℂ)) (propagator q t) := by
  obtain ⟨x,y,hx,hy,h,k⟩ := roots q ht
  have e := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_geometric_of_norm_lt_one (hx.trans_lt hq))
    (summable_norm_geometric_of_norm_lt_one (hy.trans_lt hq))
  rw [tsum_geometric_of_norm_lt_one (hx.trans_lt hq),
    tsum_geometric_of_norm_lt_one (hy.trans_lt hq)] at e
  have d : (1-x)*(1-y) = 1-2*q*t+q^2 := by rw [← h, ← k]; ring
  rw [propagator, ← d, div_eq_mul_inv, mul_inv]
  refine (e.mul_left q).congr_fun ?_
  intro l
  rw [Finset.sum_range, show (∑ i : Fin (l+1), x^i.val*y^(l-i.val)) =
    character l x y from rfl, character_angle h k, pow_succ']
  ring

theorem twoPoint_series (p : ℕ) {q : ℂ} (hq : ‖q‖ < 1) {t : ℝ} (ht : |t| ≤ 1) :
    HasSum (fun nl : ℕ × ℕ => ((level p nl.1 nl.2:ℂ) / (p+1)) *
      q^(2*nl.1+nl.2+(p+2)) * (zonal nl.2 t:ℂ)) (twoPoint (p+2) q t) := by
  obtain ⟨x,y,hx,hy,h,k⟩ := roots q ht
  have e := (kernel_series p (hx.trans_lt hq) (hy.trans_lt hq)).mul_left (q^(p+2) / (p+1))
  have d : (1-x)*(1-y) = 1-2*q*t+q^2 := by rw [← h, ← k]; ring
  have hp : (p:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
  have eq : twoPoint (p+2) q t =
      q^(p+2) / (p+1) * (((p:ℂ)+1) / ((1-x)*(1-y))^(p+2)) := by
    rw [twoPoint, propagator, div_pow, d, ← mul_div_assoc, div_mul_cancel₀ _ hp]
  rw [eq]
  refine e.congr_fun ?_
  intro nl
  rw [character_angle h k, k, ← pow_mul, pow_add, pow_add]
  ring

end
end Theory.Cylinder
