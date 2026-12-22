import math.CornerChamber

/-!
# An explicit finite rational mesh in the modular chamber

Round the two coordinates up in steps of 1/(2m). At height Y this
needs at most (m+1)(2mY+1) candidate nodes, before discarding nodes
outside the band. The error in distance is strictly less than 1/m.
-/
namespace Theory.SelfDualCorner
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSCharges Set Filter Topology Metric

def node (m i j : ℕ) : ℂ := ⟨(i:ℝ)/(2*m),(j:ℝ)/(2*m)⟩

variable {m Y : ℕ} {r : ℝ}

theorem rise (p : 0 < m) (x : ℝ) (b : 0 ≤ x) :
    x ≤ (⌈x*(2*m)⌉₊:ℝ)/(2*m) ∧ (⌈x*(2*m)⌉₊:ℝ)/(2*m) - x < 1/(2*m) := by
  have a : 0 < (2:ℝ)*m := by positivity
  refine ⟨(le_div_iff₀ a).mpr (Nat.le_ceil _),?_⟩
  rw [sub_lt_iff_lt_add,div_lt_iff₀ a,add_mul,div_mul_cancel₀ _ a.ne',add_comm]
  exact Nat.ceil_lt_add_one (mul_nonneg b a.le)

theorem grid (p : 0 < m) (h : 1/(m:ℝ) ≤ r/2) {τ : ℂ} (u : τ ∈ band r Y) :
    ∃ i ≤ m, ∃ j ≤ 2*m*Y, node m i j ∈ band (r/2) Y ∧ dist (node m i j) τ < 1/(m:ℝ) := by
  let i := ⌈τ.re*(2*m)⌉₊
  let j := ⌈τ.im*(2*m)⌉₊
  let z := node m i j
  have a : 0 < (2:ℝ)*m := by positivity
  have b : (m:ℝ)/(2*m) = 1/2 := by field_simp
  have s : i ≤ m := by
    apply Nat.ceil_le.mpr
    rw [← le_div_iff₀ a,b]
    exact u.1.2.2.1
  have t : j ≤ 2*m*Y := by
    apply Nat.ceil_le.mpr
    push_cast
    rw [mul_comm (2*(m:ℝ))]
    exact mul_le_mul_of_nonneg_right u.2.2 a.le
  have e : τ.re ≤ z.re ∧ z.re - τ.re < 1/(2*m) := rise p τ.re u.1.2.1
  have f : τ.im ≤ z.im ∧ z.im - τ.im < 1/(2*m) := rise p τ.im u.1.1.le
  have c : z.re ≤ 1/2 :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr s) a.le).trans_eq b
  have g : z.im ≤ Y := by
    change (j:ℝ)/(2*m) ≤ Y
    rw [div_le_iff₀ a,mul_comm]
    exact_mod_cast t
  have l : dist z τ < 1/(m:ℝ) := by
    rw [dist_eq_norm]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    rw [Complex.sub_re,Complex.sub_im,abs_of_nonneg (sub_nonneg.mpr e.1),
      abs_of_nonneg (sub_nonneg.mpr f.1)]
    apply (add_lt_add e.2 f.2).trans_eq
    field_simp
    ring
  refine ⟨i,s,j,t,⟨northeast u.1 e.1 f.1 c,?_,g⟩,l⟩
  have y := dist_triangle τ z corner
  rw [dist_comm τ z] at y
  change r/2 ≤ dist z corner
  linarith only [u.2.1,h,l,y]

end
end Theory.SelfDualCorner
