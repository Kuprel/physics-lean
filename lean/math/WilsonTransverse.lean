import math.WilsonPower

/-!
# Transverse displacement of a reflection-positive correlation

The spatial second difference at nonzero displacement is estimated
by two derivatives on the time axis. No representation by a spectral
measure is needed, and an additive plateau cancels identically.
-/

set_option autoImplicit false

namespace Theory.WilsonLaplace
noncomputable section
open Filter Topology Set WilsonJet WilsonAxes WilsonForms WilsonForms.Combo
open scoped ContDiff

section Comparison

variable {f d e : ℝ → ℝ} {s : ℝ}

private theorem increasing (a : ∀ x, HasDerivAt f (d x) x) (z : 0 ≤ f 0)
    (p : ∀ x, 0 ≤ x → 0 ≤ d x) (q : 0 ≤ s) : 0 ≤ f s := by
  rcases q.eq_or_lt with rfl|r
  · exact z
  obtain ⟨x,b,u⟩ := mvt r (fun t _ => a t)
  linarith only [u,z,mul_nonneg r.le (p _ b.1)]

private theorem twice_up (a : ∀ x, HasDerivAt f (d x) x)
    (b : ∀ x, HasDerivAt d (e x) x) (u : 0 ≤ f 0) (v : 0 ≤ d 0)
    (w : ∀ x, 0 ≤ x → 0 ≤ e x) (q : 0 ≤ s) : 0 ≤ f s :=
  increasing a u (fun _ => increasing b v w) q

private theorem minus_arg (a : ∀ x, HasDerivAt f (d x) x) (x : ℝ) :
    HasDerivAt (fun y => f (-y)) (-d (-x)) x := by
  simpa only [zero_sub] using (a (0-x)).comp_const_sub 0 x

def loss (f : ℝ → ℝ) (x : ℝ) := 2*f 0 - f x - f (-x)

private theorem loss_diff (a : ∀ x, HasDerivAt f (d x) x) (x : ℝ) :
    HasDerivAt (loss f) (-d x + d (-x)) x := by
  simpa only [sub_neg_eq_add] using! ((a x).const_sub (2*f 0)).sub (minus_arg a x)

private theorem quadratic_bound (a : ∀ x, HasDerivAt f (d x) x)
    (b : ∀ x, HasDerivAt d (e x) x)
    (h : ∀ x, 0 ≤ x → 0 ≤ loss (fun y => -e y) x) (q : 0 ≤ s) :
    loss f s ≤ s^2 * -e 0 := by
  apply sub_nonneg.mp
  apply twice_up (d:=fun x => 2*x*(-e 0) - (-d x + d (-x)))
    (e:=fun x => 2*(-e 0) - (-e x - e (-x))) _ _ _ _ _ q
  · intro x
    convert (((hasDerivAt_id' x).pow 2).mul_const (-e 0)).sub (loss_diff a x) using 1 <;> try rfl
    norm_num
  · intro x
    convert (((hasDerivAt_id' x).const_mul 2).mul_const (-e 0)).sub
      ((b x).neg.add (minus_arg b x)) using 1 <;> try rfl
    ring
  · simp [loss]; linarith
  · simp
  · intro x p
    have r := h x p
    unfold loss at r
    linarith



private theorem quartic_bound (a : ∀ x, HasDerivAt f (d x) x)
    (b : ∀ x, HasDerivAt d (e x) x)
    {A : ℝ} (h : ∀ x, 0 ≤ x → loss (fun y => -e y) x ≤ x^2*A) (q : 0 ≤ s) :
    s^2 * -e 0 - s^4*A/12 ≤ loss f s := by
  apply sub_nonneg.mp
  apply twice_up (d:=fun x => -d x + d (-x) - (2*x*(-e 0) - 4*x^3*A/12))
    (e:=fun x => -e x - e (-x) - (2*(-e 0) - x^2*A)) _ _ _ _ _ q
  · intro x
    have t := hasDerivAt_id' x
    convert (loss_diff a x).sub (((t.pow 2).mul_const (-e 0)).sub
      (((t.pow 4).mul_const A).div_const 12)) using 1 <;> try rfl
    norm_num
  · intro x
    have t := hasDerivAt_id' x
    convert ((b x).neg.add (minus_arg b x)).sub (((t.const_mul 2).mul_const (-e 0)).sub
      ((((t.pow 3).const_mul 4).mul_const A).div_const 12)) using 1 <;> try rfl
    ring
  · simp [loss]; linarith
  · simp
  · intro x p
    have r := h x p
    unfold loss at r
    linarith



end Comparison

variable {t i j : Index} {F : V → ℝ} {r s : ℝ}

def spread (i : Index) (F : V → ℝ) (x : V) := -D i (D i F) x

theorem Regular.spread (h : Regular t F) (i : Index) :
    Regular t (WilsonLaplace.spread i F) :=
  fun _ q => ((h.d i |>.d i) _ q).neg

theorem spread_twice (i j : Index) (F : V → ℝ) (x : V) :
    spread i (spread j F) x = D i (D i (D j (D j F))) x := by
  have u : D i (spread j F) = fun y => -D i (D j (D j F)) y := by
    funext y
    simp [D,dir,show spread j F = fun x => -D j (D j F) x from rfl,fderiv_fun_neg]
    rfl
  rw [spread,u]
  simp [D,dir,fderiv_fun_neg]
  rfl

theorem PositiveTime.spread_positive (a : PositiveTime t F) (h : Regular t F) (b : i ∈ side t) :
    PositiveTime t (WilsonLaplace.spread i F) := by
  have p : Positive (kernel (above t) (mirror t) (fun _ _ : Unit => F)) :=
    a.pull (fun x : Unit × above t => atom x.2)
  have z := (lift_positive (up_open t) above_add (fun _ _ => h) p).pull
    (fun x : above t => atom (((),some (axis i)),x))
  simpa only [atom_pair,kernel,lifted,Option.map_some,mirror_side b,op,dir,map_neg] using! z

theorem PositiveTime.axis (a : PositiveTime t F) (p : 0 < r) :
    0 ≤ F (spine t r) := by
  have u := a (atom (onRay t _ (half_pos p)))
  rwa [atom_pair,joint,add_halves] at u

def across (t i : Index) (F : V → ℝ) (r s : ℝ) := F (spine t r + s • axis i)

theorem across_above (b : i ∈ side t) (p : 0 < r) (s : ℝ) :
    spine t r + s • axis i ∈ above t := by
  simp [above,axis, spine,(side_iff.mp b).symm,p]

theorem across_diff (h : Regular t F) (b : i ∈ side t) (p : 0 < r) (s : ℝ) :
    HasDerivAt (across t i F r) (across t i (D i F) r s) s :=
  (diff (h _ (across_above b p s))).hasFDerivAt.comp_hasDerivAt s
    (line (axis i) (spine t r) s)


theorem PositiveTime.loss_nonneg (a : PositiveTime t F)
    (b : i ∈ side t) (p : 0 < r) (s : ℝ) :
    0 ≤ loss (across t i F r) s := by
  let x := onRay t _ (half_pos p)
  let y : above t := ⟨_,across_above b (half_pos p) s⟩
  have c := a (sub (atom x) 1 (atom y))
  have z : spine t (r/2) + spine t (r/2) = spine t r := by
    rw [spine,← add_smul,add_halves,spine]
  simp only [left,right,atom_pair,one_mul,x,y,onRay,map_add,map_smul,mirror_spine,
    mirror_side b,smul_neg,← add_assoc,z,add_right_comm (spine t (r/2)) _ (spine t (r/2)),
    neg_add_cancel_right] at c
  simp only [loss,across,zero_smul,add_zero,neg_smul]
  linarith only [c]

theorem PositiveTime.quadratic (a : PositiveTime t F)
    (h : Regular t F) (b : i ∈ side t) (p : 0 < r) (q : 0 ≤ s) :
    loss (across t i F r) s ≤ s^2 * spread i F (spine t r) := by
  have u := quadratic_bound (across_diff h b p) (across_diff (h.d i) b p)
    (fun x _ => (a.spread_positive h b).loss_nonneg b p x) q
  simpa only [across,zero_smul,add_zero] using! u

theorem PositiveTime.quartic (a : PositiveTime t F)
    (h : Regular t F) (b : i ∈ side t) (p : 0 < r) (q : 0 ≤ s) :
    s^2 * spread i F (spine t r) - s^4*spread i (spread i F) (spine t r)/12 ≤
      loss (across t i F r) s := by
  have u := quartic_bound (across_diff h b p) (across_diff (h.d i) b p)
    (fun _ j => (a.spread_positive h b).quadratic (h.spread i) b p j) q
  simpa only [across,zero_smul,add_zero] using! u


/-- Sum over both signs of each transverse coordinate. -/
def transverse (t : Index) (F : V → ℝ) (r s : ℝ) :=
  ∑ i ∈ side t, loss (across t i F r) s

theorem transverse_bounds (h : Regular t F) (a : PositiveTime t F) (p : 0 < r) (q : 0 ≤ s) :
    0 ≤ transverse t F r s ∧
    transverse t F r s ≤ s^2 * -L t F (spine t r) ∧
    s^2 * -L t F (spine t r) - s^4 * L t (L t F) (spine t r)/12 ≤ transverse t F r s := by
  have d : -L t F (spine t r) = ∑ i ∈ side t, spread i F (spine t r) :=
    (Finset.sum_neg_distrib (s:=side t) (f:=fun i => D i (D i F) (spine t r))).symm
  rw [d, Finset.mul_sum]
  refine ⟨Finset.sum_nonneg fun _ b => a.loss_nonneg b p s,
    Finset.sum_le_sum fun _ b => a.quadratic h b p q,?_⟩
  have j : ∑ i ∈ side t, spread i (spread i F) (spine t r) ≤ L t (L t F) (spine t r) := by
    rw [← lap_square h (spine_above t p),Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i b
    simp only [← spread_twice]
    exact Finset.single_le_sum
      (fun k u => ((a.spread_positive h b).spread_positive (h.spread i) u).axis p) b
  refine le_trans (sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left j (by positivity)) (by norm_num)) _) ?_
  rw [Finset.mul_sum,Finset.sum_div,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun _ b => a.quartic h b p q


end
end Theory.WilsonLaplace
