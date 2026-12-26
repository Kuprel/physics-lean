import Mathlib
import math.Irreducible

/-!
# Exponential decay from arbitrarily sparse observations

A nonnegative signal that is log convex at midpoints and right continuous
at zero admits no hidden slower tail. The observation times need not lie
on a grid or have bounded gaps. Only a cofinal subsequence is required.
-/

namespace Theory.SparseDamping
noncomputable section
open Filter Topology Set Real

variable {f : ℝ → ℝ}

/-- Consecutive increments on a regular mesh increase. -/
private theorem mesh (h : ∀ x y, 0 ≤ x → 0 ≤ y → 2*f (x+y) ≤ f x + f (x+y+y))
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (n : ℕ) :
    f (r+s) + n*(f (r+s)-f r) ≤ f (r+(n+1:ℝ)*s) ∧
      f (r+s)-f r ≤ f (r+(n+1:ℝ)*s) - f (r+n*s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step := h (r+n*s) s (by positivity) hs
    rw [show r+n*s+s = r+(n+1:ℝ)*s by ring,
      show r+(n+1:ℝ)*s+s = r+(n+1+1:ℝ)*s by ring] at step
    push_cast
    constructor <;> linarith [ih.1,ih.2,show ((n:ℝ)+1)*(f (r+s)-f r) =
      n*(f (r+s)-f r)+(f (r+s)-f r) by ring]

/-- Choose the mesh so that the first step ends at the desired point and
the last one at an observed time. Its starting point tends to zero. -/
theorem maximum (h : ∀ x y, 0 ≤ x → 0 ≤ y → 2*f (x+y) ≤ f x + f (x+y+y))
    (c : ContinuousWithinAt f (Ici 0) 0) {C : ℝ} (b : ∃ᶠ s in atTop, f s ≤ C)
    (t : ℝ) (ht : 0 ≤ t) : f t ≤ f 0 := by
  rcases ht.eq_or_lt with eq|pos
  · rw [← eq]
  by_contra! bad
  obtain ⟨a,h0,ha⟩ := exists_between bad
  obtain ⟨δ,d,u⟩ := Metric.mem_nhdsWithin_iff.mp
    (show {x | f x < a} ∈ 𝓝[≥] (0:ℝ) from c.eventually_lt_const h0)
  let K := max 1 (max (t/δ) ((C-f t)/(f t-a)))
  obtain ⟨T,hT,tk⟩ := (b.and_eventually (eventually_gt_atTop ((K+1)*t))).exists
  let n := ⌊T/t⌋₊
  have kn : K < (n:ℝ) := by
    have v : T/t < (n:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [(lt_div_iff₀ pos).mpr tk]
  obtain ⟨one,g⟩ := max_lt_iff.mp kn
  obtain ⟨small,big⟩ := max_lt_iff.mp g
  have hn : 0 < (n:ℝ) := zero_lt_one.trans one
  have left : n*t ≤ T := by
    apply (le_div_iff₀ pos).mp
    have k1 : 1 ≤ K := le_max_left _ _
    exact Nat.floor_le (by linarith [(lt_div_iff₀ pos).mpr tk])
  have right : T < ((n:ℝ)+1)*t := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  let r := (((n:ℝ)+1)*t-T)/n
  have rp : 0 ≤ r := (div_pos (sub_pos.mpr right) hn).le
  have rt : r ≤ t := by
    apply (div_le_iff₀ hn).mpr
    nlinarith
  have rd : r < δ := by
    apply (div_lt_iff₀ hn).mpr
    linarith [(div_lt_iff₀ d).mp small]
  have fr : f r < a := u ⟨by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg rp]; exact rd,rp⟩
  have v := (mesh h rp (sub_nonneg.mpr rt) n).1
  have e : r+((n:ℝ)+1)*(t-r) = T := by
    have z : r*n = ((n:ℝ)+1)*t-T := div_mul_cancel₀ _ hn.ne'
    linarith
  rw [e,add_sub_cancel] at v
  linarith [mul_lt_mul_of_pos_left fr hn,(div_lt_iff₀ (sub_pos.mpr ha)).mp big]

/-- A prefactor and arbitrarily large gaps between readings both disappear
from the global conclusion. -/
theorem decay (nonneg : ∀ t, 0 ≤ t → 0 ≤ f t)
    (mid : ∀ x y, 0 ≤ x → 0 ≤ y → f (x+y)^2 ≤ f x * f (x+y+y))
    (c : ContinuousWithinAt f (Ici 0) 0) {C d : ℝ}
    (b : ∃ᶠ t in atTop, f t ≤ C * exp (-d*t)) (t : ℝ) (ht : 0 ≤ t) :
    f t ≤ f 0 * exp (-d*t) := by
  let g (t : ℝ) := f t * exp (d*t)
  have gc : ContinuousWithinAt g (Ici 0) 0 := c.mul (by fun_prop)
  have gb : ∃ᶠ s in atTop, g s ≤ C := by
    refine b.mono fun s hs => ?_
    simpa [g,neg_mul,exp_neg,mul_assoc,(exp_pos _).ne'] using
      mul_le_mul_of_nonneg_right hs (exp_pos (d*s)).le
  have gm (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      2*g (x+y) ≤ g x + g (x+y+y) := by
    have k : g (x+y)^2 ≤ g x * g (x+y+y) := by
      unfold g
      rw [mul_pow,mul_mul_mul_comm (f x),sq (exp _),← exp_add,← exp_add,
        show d*(x+y)+d*(x+y)=d*x+d*(x+y+y) by ring]
      exact mul_le_mul_of_nonneg_right (mid x y hx hy) (exp_pos _).le
    have gn (s) (hs : 0 ≤ s) : 0 ≤ g s := mul_nonneg (nonneg _ hs) (exp_pos _).le
    nlinarith only [k,sq_nonneg (g x - g (x+y+y)),gn x hx,gn (x+y+y) (by linarith)]
  have u := maximum gm gc gb t ht
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  simpa [g] using u

end
end Theory.SparseDamping
