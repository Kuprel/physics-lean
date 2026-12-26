import Mathlib
import math.Irreducible

/-!
# A family of interior profiles for the same optical exterior

The added term is c·max(9−x,0)³ in squared areal radius x. It has
two derivatives, both vanishing at the join. The coefficient places
the inner zero at the chosen radius R between 39/20 and 2.
-/
namespace Theory.EventGeometry.Spherical.Layer
noncomputable section
open Real Set Filter Topology

def depth (x : ℝ) := max (9-x) 0

theorem depth_nonneg (x : ℝ) : 0 ≤ depth x := le_max_right _ _
theorem inner {x : ℝ} (e : x ≤ 9) : depth x = 9-x := max_eq_left (sub_nonneg.mpr e)
theorem outer {x : ℝ} (e : 9 ≤ x) : depth x = 0 := max_eq_right (sub_nonpos.mpr e)

theorem depth_pow (x : ℝ) (n : ℕ) (k : 1 < n) :
    HasDerivAt (fun y => depth y ^ n) (-(n:ℝ)*depth x^(n-1)) x := by
  have left (t : ℝ) : HasDerivAt (fun y : ℝ => (9-y)^n) (-(n:ℝ)*(9-t)^(n-1)) t := by
    apply (((hasDerivAt_id' t).const_sub 9).pow n).congr_deriv
    ring
  have np : n ≠ 0 := by omega
  have mp : n-1 ≠ 0 := by omega
  rcases lt_trichotomy x 9 with h|rfl|h
  · rw [inner h.le]
    exact (left x).congr_of_eventuallyEq ((gt_mem_nhds h).mono fun y hy => by simp only [inner (le_of_lt hy)])
  · have a := left 9
    rw [sub_self,zero_pow mp,mul_zero] at a
    rw [outer le_rfl,zero_pow mp,mul_zero]
    have u : HasDerivWithinAt (fun y => depth y ^ n) 0 (Iic 9) 9 :=
      a.hasDerivWithinAt.congr_of_mem (fun _ e => by rw [inner e]) (by simp)
    have v : HasDerivWithinAt (fun y => depth y ^ n) 0 (Ici 9) 9 :=
      (hasDerivAt_const 9 (0:ℝ)).hasDerivWithinAt.congr_of_mem
        (fun _ e => by rw [outer e,zero_pow np]) (by simp)
    apply hasDerivWithinAt_univ.mp
    simpa only [Iic_union_Ici] using u.union v
  · rw [outer h.le,zero_pow mp,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    rw [outer (le_of_lt hy),zero_pow np]

def gain (r : ℝ) := (2/r-1)/(9-r^2)^3

structure Allowed (r : ℝ) : Prop where
  lower : 39/20 ≤ r
  upper : r ≤ 2

variable {r x : ℝ}

theorem Allowed.positive (a : Allowed r) : 0 < r := by linarith [a.lower]
theorem Allowed.floor (a : Allowed r) : 3 < r^2 :=
  by nlinarith [a.lower]
theorem Allowed.roof (a : Allowed r) : r^2 ≤ 4 :=
  by nlinarith [a.positive,a.upper]

theorem Allowed.gain_nonneg (a : Allowed r) : 0 ≤ gain r := by
  have e : 1 ≤ 2/r := by rw [le_div_iff₀ a.positive]; linarith [a.upper]
  exact div_nonneg (sub_nonneg.mpr e) (pow_nonneg (by linarith [a.roof]) _)

theorem Allowed.at_zero (a : Allowed r) :
    1-2/√(r^2) + gain r * depth (r^2)^3 = 0 := by
  rw [sqrt_sq a.positive.le,inner (by linarith [a.roof]),gain,
    div_mul_cancel₀ _ (pow_ne_zero 3 (by linarith [a.roof]))]
  ring

theorem Allowed.budget (a : Allowed r) (h : r^2 ≤ x) :
    gain r * depth x^2 ≤ 1/195 ∧ gain r * depth x ≤ 1/975 := by
  have b : 5 ≤ 9-r^2 := by linarith [a.roof]
  have p : 0 < 9-r^2 := by linarith
  have u : depth x ≤ 9-r^2 := max_le (by linarith) (by linarith)
  have g : gain r * (9-r^2)^3 ≤ 1/39 := by
    rw [gain,div_mul_cancel₀ _ (by positivity)]
    have : 2/r ≤ 40/39 := (div_le_iff₀ a.positive).mpr (by linarith [a.lower])
    linarith
  have c := a.gain_nonneg
  have b1 := mul_le_mul_of_nonneg_left b (show 0 ≤ gain r * (9-r^2)^2 by positivity)
  have b2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) b 2)
    (show 0 ≤ gain r * (9-r^2) by positivity)
  constructor
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (depth_nonneg _) u 2) c).trans
      (by linarith only [b1,g])
  · exact (mul_le_mul_of_nonneg_left u c).trans (by linarith only [b2,g])

theorem Allowed.signs (a : Allowed r) (h : r^2 ≤ x) :
    0 < 1/(x*√x) - 3*gain r*depth x^2 ∧
    -3/(2*x^2*√x) + 6*gain r*depth x < 0 := by
  have o := a.positive
  have u := lt_of_lt_of_le (sq_pos_of_pos o) h
  rcases le_total 9 x with p|p
  · rw [outer p]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_zero,add_zero]
    exact ⟨by positivity,div_neg_of_neg_of_pos (by norm_num) (by positivity)⟩
  have y : √x ≤ 3 := (sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
  obtain ⟨m,n⟩ := a.budget h
  have d := mul_le_mul p y (sqrt_nonneg _) (by norm_num)
  have e := mul_le_mul (pow_le_pow_left₀ u.le p 2) y (sqrt_nonneg _) (by norm_num)
  have f : 1/27 ≤ 1/(x*√x) := by rw [le_div_iff₀ (by positivity)]; linarith
  have g : -3/(2*x^2*√x) ≤ -(1/162) := by rw [div_le_iff₀ (by positivity)]; linarith
  constructor <;> linarith only [f,g,m,n]

end
end Theory.EventGeometry.Spherical.Layer
