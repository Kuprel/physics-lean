import math.WilsonBumpEffect

/-!
# The number of links with an influence on a line

A site of level J has at most |brick A m|^J sites of the original lattice in its block (`fiber_card`).
So at most a constant times |brick A m|^J links have an influence on a line of level J (`source_card`).
-/

set_option autoImplicit false

namespace Theory.WilsonNoise
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonMesh Theory.WilsonBump
noncomputable section

variable [Extra] {A : Finset Axis} {m : ℕ}

theorem fiber_card {S : Finset (Axis → ℤ)} (hS : ∀ p ∈ S, ∀ c ∉ A, p c = 0) (J : ℕ)
    (h : Axis → ℤ) : (S.filter fun p => home m J p = h).card ≤ (brick A m).card^J := by
  classical
  induction J generalizing h with
  | zero =>
    rw [pow_zero,card_le_one]
    intro a ha b hb
    exact ((mem_filter.mp ha).2 : a = h).trans ((mem_filter.mp hb).2 : b = h).symm
  | succ J ih =>
    have sub : S.filter (fun p => home m (J+1) p = h) ⊆ (brick A m).biUnion fun b =>
        S.filter fun p => home m J p = wide m • h + b := by
      intro p hp
      obtain ⟨p1,p2⟩ := mem_filter.mp hp
      have k := home_block (m := m) (hS p p1) J
      rw [p2] at k
      exact mem_biUnion.mpr ⟨_,k,mem_filter.mpr ⟨p1,(add_sub_cancel _ _).symm⟩⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum fun b _ => ih _).trans_eq ?_))
    rw [sum_const,smul_eq_mul,pow_succ,mul_comm]

/-- The number of lines near a site. -/
def crowd (A : Finset Axis) : ℕ := (brick A 2).card * A.card

theorem crowd_pos (h : A.Nonempty) : 1 ≤ crowd A :=
  Nat.mul_pos (card_pos.mpr ⟨0,zero_brick⟩) (card_pos.mpr h)

/-- The links with an influence on the line e of level J. -/
def sources (A : Finset Axis) (m J : ℕ) (T : Finset Cell) (e : Cell) : Finset Cell :=
  T.filter fun l => e ∈ near A (home m J l.1)

theorem source_card {T : Finset Cell} (hT : ∀ l ∈ T, l.2 ∈ A ∧ ∀ c ∉ A, l.1 c = 0) (J : ℕ)
    (e : Cell) : (sources A m J T e).card ≤ crowd A * (brick A m).card^J := by
  classical
  have sub : sources A m J T e ⊆ (brick A 2 ×ˢ A).biUnion fun z =>
      ((T.image Prod.fst).filter fun p => home m J p = e.1 - z.1).image fun p => (p,z.2) := by
    intro l hl
    obtain ⟨l1,l2⟩ := mem_filter.mp hl
    refine mem_biUnion.mpr ⟨(e.1 - home m J l.1,l.2),mem_product.mpr ⟨(mem_near.mp l2).1,(hT l l1).1⟩,
      mem_image.mpr ⟨l.1,mem_filter.mpr ⟨mem_image.mpr ⟨l,l1,rfl⟩,(sub_sub_cancel _ _).symm⟩,rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun z _ => card_image_le.trans (fiber_card (A := A) ?_ J _)).trans_eq ?_
  · intro p hp
    obtain ⟨l,l1,rfl⟩ := mem_image.mp hp
    exact (hT l l1).2
  · rw [sum_const,smul_eq_mul,card_product,crowd]

/-- The factors of the block averages against the number of links: the squares of the first
differences. -/
theorem ratio_sq (h : 2 ≤ A.card) (J : ℕ) :
    ((brick A m).card : ℝ)^J * (ratio A m^J)^2 ≤ 1 := by
  have c : (0:ℝ) < (brick A m).card := by
    rw [brick_card]
    positivity
  have e : ((brick A m).card : ℝ)^J * (ratio A m^J)^2 = ((2*m+1) * ratio A m)^J := by
    rw [← pow_mul,mul_comm J 2,pow_mul,← mul_pow]
    congr 1
    unfold ratio
    field_simp
  rw [e]
  refine pow_le_one₀ (mul_nonneg (by positivity) ratio_nonneg) ?_
  have k := mul_le_mul_of_nonneg_left (ratio_le (m := m) h) (by positivity : (0:ℝ) ≤ 2*m+1)
  rwa [mul_one_div_cancel (by positivity)] at k

/-- The factors of the block averages against the number of links: the second differences. -/
theorem ratio_one (J : ℕ) : ((brick A m).card : ℝ)^J * ratio A m^J = (2*m+1)^J := by
  have c : (0:ℝ) < (brick A m).card := by
    rw [brick_card]
    positivity
  rw [← mul_pow]
  congr 1
  unfold ratio
  field_simp

end
end Theory.WilsonNoise
