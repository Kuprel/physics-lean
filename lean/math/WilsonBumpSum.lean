import math.WilsonBump

/-!
# Which links a block average uses

Let y be a site of the coarse lattice. The average for the line from y to y + e_c uses only links in the
directions A near the site B y (`reach`). If it uses a link near a site p with |p| ≤ m, then y is
near 0 (`near_reach`). A sum over the lines near a site of the coarse lattice counts each link of the
fine lattice at most B times with the weight 1/|brick A m| (`column`).
-/

set_option autoImplicit false

namespace Theory.WilsonBump
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh
open scoped BigOperators
noncomputable section

variable [Extra] {A : Finset Axis} {m : ℕ}

theorem unit_apply (c i : Axis) : (unit c : Axis → ℤ) i = if i = c then 1 else 0 := by
  simp only [unit,Pi.single_apply]

theorem within_low {y : Axis → ℤ} {c : Axis} {e : Cell}
    (h : Within (wide m • y - rad A m) (wide m • (y + unit c) + rad A m) e) (i : Axis) :
    wide m * y i - (if i ∈ A then (m:ℤ) else 0) ≤ e.1 i := by
  have a := h.1 i
  simp only [rad,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at a
  exact a

theorem within_high {y : Axis → ℤ} {c : Axis} {e : Cell}
    (h : Within (wide m • y - rad A m) (wide m • (y + unit c) + rad A m) e) (i : Axis) :
    e.1 i + (if i = e.2 then 1 else 0) ≤
      wide m * (y i + if i = c then 1 else 0) + if i ∈ A then (m:ℤ) else 0 := by
  have a := h.2 i
  simp only [rad,Pi.add_apply,Pi.smul_apply,smul_eq_mul,unit_apply] at a
  exact a

/-- The links used by the lines at the sites y near 0. -/
theorem reach {y : Axis → ℤ} (hy : y ∈ brick A 2) {c : Axis} (hc : c ∈ A) {e : Cell}
    (h : Within (wide m • y - rad A m) (wide m • (y + unit c) + rad A m) e) :
    e.2 ∈ A ∧ e.1 ∈ brick A (8*m+4) := by
  have z (i : Axis) (hi : i ∉ A) : e.1 i = 0 ∧ i ≠ e.2 := by
    have a := within_low h i
    have b := within_high h i
    have q := mem_brick.mp hy i
    have ic : i ≠ c := fun k => hi (k ▸ hc)
    rw [ite_eq_right hi] at a b q
    rw [q,ite_eq_right ic] at b
    rw [q] at a
    split_ifs at b with k
    · omega
    · exact ⟨by omega,k⟩
  refine ⟨?_,mem_brick.mpr fun i => ?_⟩
  · by_contra k
    exact (z _ k).2 rfl
  · split_ifs with hi
    · have a := within_low h i
      have b := within_high h i
      have q := mem_brick.mp hy i
      rw [ite_eq_left hi] at a b q
      unfold wide at a b
      push_cast at q ⊢
      have m0 : (0:ℤ) ≤ m := Nat.cast_nonneg m
      have l1 : (2*(m:ℤ)+1) * (-2) ≤ (2*(m:ℤ)+1) * y i :=
        mul_le_mul_of_nonneg_left q.1 (by omega)
      have l2 : (2*(m:ℤ)+1) * (y i + if i = c then 1 else 0) ≤ (2*(m:ℤ)+1) * 3 := by
        refine mul_le_mul_of_nonneg_left ?_ (by omega)
        split_ifs <;> omega
      constructor
      · omega
      · split_ifs at b l2 <;> omega
    · exact (z i hi).1

/-- A line which uses a link near a site p of the block of 0 starts near 0. -/
theorem near_reach (hm : 1 ≤ m) {p : Axis → ℤ} (hp : p ∈ brick A m) {y : Axis → ℤ} {c : Axis}
    (hc : c ∈ A) {e : Cell} (he : e ∈ near A p)
    (h : Within (wide m • y - rad A m) (wide m • (y + unit c) + rad A m) e) : y ∈ brick A 2 := by
  rw [mem_brick]
  intro i
  have a := within_low h i
  have b := within_high h i
  have q := mem_brick.mp hp i
  have t := mem_brick.mp (mem_near.mp he).1 i
  rw [Pi.sub_apply] at t
  have m1 : (1:ℤ) ≤ m := by exact_mod_cast hm
  split_ifs with hi
  · rw [ite_eq_left hi] at a b q t
    unfold wide at a b
    push_cast at t ⊢
    constructor
    · by_contra k
      have k' : (y i + if i = c then 1 else 0) ≤ -2 := by split_ifs <;> omega
      have l := mul_le_mul_of_nonneg_left k' (by omega : (0:ℤ) ≤ 2*(m:ℤ)+1)
      split_ifs at b l <;> omega
    · by_contra k
      have l := mul_le_mul_of_nonneg_left (by omega : 3 ≤ y i) (by omega : (0:ℤ) ≤ 2*(m:ℤ)+1)
      omega
  · have ic : i ≠ c := fun k => hi (k ▸ hc)
    rw [ite_eq_right hi] at a b q t
    rw [ite_eq_right ic] at b
    simp only [add_zero] at b
    have w := wide_pos m
    have e0 : e.1 i = 0 := by omega
    rw [e0] at a b
    have b' : 0 ≤ wide m * y i := by split_ifs at b <;> omega
    have a' : wide m * y i ≤ 0 := by omega
    exact le_antisymm (nonpos_of_mul_nonpos_right a' w) (nonneg_of_mul_nonneg_right b' w)

theorem lane_within {y b : Axis → ℤ} (hb : b ∈ brick A m) {c : Axis} (hc : c ∈ A) {k : ℕ}
    (hk : k < 2*m+1) : Within (wide m • y - rad A m) (wide m • (y + unit c) + rad A m)
      (wide m • y + b + (k:ℤ) • unit c,c) := by
  obtain ⟨b1,b2⟩ := brick_rad hb
  refine ⟨fun i => ?_,fun i => ?_⟩
  all_goals
    have q1 := b1 i
    have q2 := b2 i
    simp only [rad,Pi.neg_apply] at q1 q2
    simp only [rad,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,unit_apply]
    by_cases j : i = c
  · subst j
    simp only [ite_true] at q1 q2 ⊢
    omega
  · simp only [ite_eq_right j,add_zero,mul_zero]
    omega
  · subst j
    simp only [ite_true] at q1 q2 ⊢
    unfold wide
    have hk' : (k:ℤ) < 2*m+1 := by exact_mod_cast hk
    nlinarith only [q1,q2,hk']
  · simp only [ite_eq_right j,add_zero,mul_zero]
    omega

/-- The blocks do not overlap. -/
theorem brick_inj {y y' b b' : Axis → ℤ} (hb : b ∈ brick A m) (hb' : b' ∈ brick A m)
    (h : wide m • y + b = wide m • y' + b') : y = y' ∧ b = b' := by
  have e : y = y' := by
    funext i
    have k := congrFun h i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at k
    have q := abs_le.mp (WilsonBend.brick_abs hb i)
    have q' := abs_le.mp (WilsonBend.brick_abs hb' i)
    unfold wide at k
    have m0 : (0:ℤ) ≤ 2*(m:ℤ)+1 := by omega
    rcases lt_trichotomy (y i) (y' i) with l | l | l
    · have := mul_le_mul_of_nonneg_left (by omega : y i + 1 ≤ y' i) m0
      nlinarith only [this,k,q,q']
    · exact l
    · have := mul_le_mul_of_nonneg_left (by omega : y' i + 1 ≤ y i) m0
      nlinarith only [this,k,q,q']
  subst e
  exact ⟨rfl,add_left_cancel h⟩

/-- The mean over the block of a sum over the links of one line. -/
def coarse {E : Type*} [AddCommMonoid E] [Module ℚ≥0 E] (A : Finset Axis) (m : ℕ) (f : Cell → E)
    (e : Cell) : E :=
  𝔼 b ∈ brick A m, ∑ k ∈ range (2*m+1), f (wide m • e.1 + b + (k:ℤ) • unit e.2,e.2)

/-- The factor by which a sum over links decreases from one level to the next. -/
def ratio (A : Finset Axis) (m : ℕ) : ℝ := (2*m+1) / (brick A m).card

theorem ratio_nonneg : 0 ≤ ratio A m := by unfold ratio; positivity

/-- **A sum over the lines counts each link at most B times.** -/
theorem column {f : Cell → ℝ} (f0 : ∀ e, 0 ≤ f e) {p : Axis → ℤ}
    (out : ∀ e, e.2 ∈ A → e ∉ near A p → f e = 0) (S : Finset (Axis → ℤ)) :
    ∑ e ∈ S ×ˢ A, coarse A m f e ≤ ratio A m * ∑ e ∈ near A p, f e := by
  have one (c : Axis) (hc : c ∈ A) (k : ℕ) :
      ∑ y ∈ S, ∑ b ∈ brick A m, f (wide m • y + b + (k:ℤ) • unit c,c) ≤
        ∑ v ∈ (brick A 2).image (p + ·), f (v,c) := by
    rw [← sum_product']
    let g (x : (Axis → ℤ) × (Axis → ℤ)) : Axis → ℤ := wide m • x.1 + x.2 + (k:ℤ) • unit c
    have inj : Set.InjOn g ↑(S ×ˢ brick A m) := by
      intro x hx x' hx' h
      have hx := mem_product.mp (mem_coe.mp hx)
      have hx' := mem_product.mp (mem_coe.mp hx')
      obtain ⟨a,b⟩ := brick_inj hx.2 hx'.2 (add_right_cancel h)
      exact Prod.ext a b
    calc _ = ∑ v ∈ (S ×ˢ brick A m).image g, f (v,c) := (sum_image inj).symm
      _ = ∑ v ∈ ((S ×ˢ brick A m).image g).filter (· ∈ (brick A 2).image (p + ·)), f (v,c) := by
          refine (sum_filter_of_ne fun v _ hv => ?_).symm
          by_contra k
          exact hv (out (v,c) hc fun h => k (mem_product.mp h).1)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun v hv => (mem_filter.mp hv).2) fun _ _ _ => f0 _
  have e (x : Cell) : coarse A m f x = ((brick A m).card : ℝ)⁻¹ *
      ∑ b ∈ brick A m, ∑ k ∈ range (2*m+1), f (wide m • x.1 + b + (k:ℤ) • unit x.2,x.2) := by
    rw [coarse,expect_eq_sum_div_card,div_eq_inv_mul]
  simp only [e]
  rw [← mul_sum,ratio,div_eq_inv_mul,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sum_product_right,near,sum_product_right,mul_sum]
  refine sum_le_sum fun c hc => ?_
  have sw : ∑ y ∈ S, ∑ b ∈ brick A m, ∑ k ∈ range (2*m+1),
      f (wide m • y + b + (k:ℤ) • unit c,c) = ∑ k ∈ range (2*m+1), ∑ y ∈ S, ∑ b ∈ brick A m,
        f (wide m • y + b + (k:ℤ) • unit c,c) := by
    rw [sum_comm]
    refine (sum_congr rfl fun y _ => sum_comm).trans ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    exact sum_comm
  refine sw.trans_le ((sum_le_sum fun k _ => one c hc k).trans_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  rfl

end
end Theory.WilsonBump
