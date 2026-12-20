import math.WilsonBendRate

/-!
# A limitation of the radial estimates

The inverse eighth power satisfies the radial identities and Gram
inequality, with strictly positive second derivative and decreasing
curvature rate. Its weighted triple cannot drop on any fixed square
root scale at late times. This example makes no assertion about the
existence of a Wilson refinement with these data.
-/

set_option autoImplicit false

namespace Theory.WilsonInvariant.PowerBarrier
noncomputable section
open Set Filter Topology Data

private theorem slope (a : ℝ) (n : ℕ) {r : ℝ} (p : 0 < r) :
    HasDerivAt (fun x : ℝ => a / x^n) (-(a*n/r^(n+1))) r := by
  have h := (hasDerivAt_const r a).div ((hasDerivAt_id' r).pow n) (pow_ne_zero n p.ne')
  simp only [Pi.pow_apply] at h
  apply h.congr_deriv
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
    ring

def exampleData : Data where
  Y r := 1 / r^8
  X r := 8 / r^9
  L r := 16 / r^10
  B r := 160 / r^11
  Z r := 640 / r^12
  pos := by intros; positivity
  down := by intros; positivity
  subharmonic := by intros; positivity
  gram := by
    intro r p
    field_simp
    norm_num
  dy := by
    intro r p
    convert slope 1 8 p using 1
    norm_num
  dx := by
    intro r p
    convert slope 8 9 p using 1
    norm_num
    field_simp
    ring
  dl := by
    intro r p
    convert slope 16 10 p using 1
    norm_num
  db := by
    intro r p
    convert slope 160 11 p using 1
    norm_num
    field_simp
    ring

theorem convex (r : ℝ) (p : 0 < r) : 0 < exampleData.second r := by
  simp only [second, exampleData]
  positivity

theorem rate {r : ℝ} (p : 0 < r) : exampleData.curvatureRate r = 10/r := by
  simp only [curvatureRate,third,second,exampleData]
  field_simp
  ring

theorem decreasing : AntitoneOn exampleData.curvatureRate (Ioi 0) := by
  intro x p y q h
  rw [rate p,rate q]
  exact div_le_div_of_nonneg_left (by norm_num) p h

theorem rate_zero : Tendsto exampleData.curvatureRate atTop (𝓝 0) :=
  ((tendsto_const_nhds (x:=(10:ℝ))).div_atTop (tendsto_id (x := (atTop : Filter ℝ)))).congr'
    ((eventually_gt_atTop (0:ℝ)).mono fun _ h => (rate h).symm)

/-- Every weighted drop requires a radius comparable with time. -/
theorem linear_lower {t x y : ℝ} (p : 0 < t) (a : 0 < x) (b : x < y)
    (h : y^5*delta exampleData.field t y < x^5*delta exampleData.field t x) :
    5*t^2 < 18*y^2 := by
  obtain ⟨z,q,v⟩ := exampleData.core_of_drop p b h
  have u := exampleData.core_necessary convex decreasing p (a.trans q.1) v
  rw [rate p] at u
  field_simp at u
  nlinarith only [u,pow_lt_pow_left₀ q.2 (a.trans q.1).le (by decide : (2:ℕ) ≠ 0)]

theorem no_drop (D : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ x y : ℝ, 0 < x → x < y → y^2 ≤ D*t →
      x^5*delta exampleData.field t x ≤ y^5*delta exampleData.field t y := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (18*D/5)] with t p w
  intro x y a b c
  by_contra! h
  nlinarith only [linear_lower p a b h,c,mul_lt_mul_of_pos_right w p]

end
end Theory.WilsonInvariant.PowerBarrier

#print axioms Theory.WilsonInvariant.PowerBarrier.no_drop
