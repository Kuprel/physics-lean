import math.WilsonFat

/-!
# The links on which fat lines and poles depend

The line of level j from X to X + B^j e_c depends on the links whose distance from this segment is at
most (B^j-1)/2 in the directions of its averages. A pole depends on the links near the segment from X
to X + e_a, and a product of poles on the links near the segment from X to X + s e_a.
-/

set_option autoImplicit false

namespace Theory.WilsonFat
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonComb Theory.WilsonField
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

section
variable {T : Type} {A : Finset Axis} {a c : Axis} {m j : ℕ} {y y' : Cell → Uni N} {X lo hi : Axis → ℤ}

theorem Same.shift {y y' : Cell → T} (h : Same lo hi y y') (Z : Axis → ℤ) :
    Same (lo - Z) (hi - Z) (shift Z y) (shift Z y') := fun e k => by
  refine h (e.1 + Z,e.2) ⟨sub_le_iff_le_add.mp k.1,?_⟩
  have b := le_sub_iff_add_le.mp k.2
  rwa [add_right_comm] at b

theorem cord_same (h : Same (X - rad A (span m j)) (X + wide m ^ j • unit c + rad A (span m j)) y y') :
    cord A m j y X c = cord A m j y' X c := by
  refine knits_same ((Same.shift h X).mono ?_ ?_)
  · rw [low,smul_zero]
    exact (by abel : X - rad A (span m j) - X = 0 - rad A (span m j)).le
  · rw [high,zero_add]
    exact (by abel : wide m ^ j • unit c + rad A (span m j) =
      X + wide m ^ j • unit c + rad A (span m j) - X).le

theorem pole_same (h : Same (X - rad (others a) (span m j)) (X + unit a + rad (others a) (span m j))
    y y') : pole a m j y X = pole a m j y' X := by
  let r := rad (others a) (span m j)
  have r0 : low (others a) m j 0 = -r := by rw [low,smul_zero,zero_sub]
  have r1 : high (others a) m j 0 = r := by rw [high,smul_zero,zero_add]
  have u0 : (0 : Axis → ℤ) ≤ unit a := unit_nonneg a
  refine ties_same ((Same.shift h X).mono ?_ ?_) ((Same.shift h (X + unit a)).mono ?_ ?_) ?_
  · rw [r0]
    exact (by abel : X - r - X = -r).le
  · rw [r1]
    calc r ≤ unit a + r := le_add_of_nonneg_left u0
      _ = _ := by abel
  · rw [r0]
    calc X - r - (X + unit a) = -r - unit a := by abel
      _ ≤ _ := sub_le_self _ u0
  · rw [r1]
    exact (by abel : r = X + unit a + r - (X + unit a)).le
  · intro z z0 z1
    rw [r0] at z0
    rw [r1] at z1
    refine h (z + X,a) ⟨?_,?_⟩
    · calc X - r = -r + X := by abel
        _ ≤ _ := add_le_add_left z0 X
    · calc z + X + unit a ≤ r + X + unit a := add_le_add_left (add_le_add_left z1 X) _
        _ = _ := by abel

theorem poles_ahead (n : ℕ) (h : Same (X - rad (others a) (span m j))
    (X + (n:ℤ) • unit a + rad (others a) (span m j)) y y') :
    poles a m j y X n = poles a m j y' X n := by
  let r := rad (others a) (span m j)
  have u0 : (0 : Axis → ℤ) ≤ unit a := unit_nonneg a
  induction n with
  | zero => rfl
  | succ n ih =>
    have n0 : (0 : Axis → ℤ) ≤ (n:ℤ) • unit a := zsmul_nonneg u0 (Nat.cast_nonneg n)
    have e : ((n+1 : ℕ) : ℤ) • (unit a : Axis → ℤ) = (n:ℤ) • unit a + unit a := by
      rw [Nat.cast_succ,add_smul,one_smul]
    rw [e] at h
    have i := ih (h.mono le_rfl (by
      calc X + (n:ℤ) • unit a + r ≤ X + (n:ℤ) • unit a + r + unit a := le_add_of_nonneg_right u0
        _ = _ := by abel))
    have k : pole a m j y (X + (n:ℤ) • unit a) = pole a m j y' (X + (n:ℤ) • unit a) :=
      pole_same (h.mono (by
        calc X - r ≤ X - r + (n:ℤ) • unit a := le_add_of_nonneg_right n0
          _ = _ := by abel) (by rw [add_assoc X]))
    rw [Nat.cast_succ,poles_succ,poles_succ,i,k]

theorem poles_same {s : ℤ} (h : Same (X + min 0 s • unit a - rad (others a) (span m j))
    (X + max 0 s • unit a + rad (others a) (span m j)) y y') :
    poles a m j y X s = poles a m j y' X s := by
  rcases Int.eq_nat_or_neg s with ⟨n,rfl | rfl⟩
  · rw [min_eq_left (Nat.cast_nonneg n),max_eq_right (Nat.cast_nonneg n),zero_smul,add_zero] at h
    exact poles_ahead n h
  · have n0 : -(n:ℤ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg n)
    rw [min_eq_right n0,max_eq_left n0,zero_smul,add_zero,neg_smul,← sub_eq_add_neg] at h
    rw [poles_neg,poles_neg,poles_ahead n (by rwa [sub_add_cancel])]

end

/-! ## Continuity -/

section
variable (A : Finset Axis) (a c : Axis) (m j : ℕ) (X : Axis → ℤ)

theorem shift_cont {T : Type} [TopologicalSpace T] (Z : Axis → ℤ) :
    Continuous (shift Z : (Cell → T) → Cell → T) := continuous_pi fun _ => continuous_apply _

theorem cord_cont : Continuous fun y : Cell → Uni N => cord A m j y X c :=
  (continuous_apply _).comp ((knits_cont A m j).comp (shift_cont X))

theorem pole_cont : Continuous fun y : Cell → Uni N => pole a m j y X :=
  (continuous_apply _).comp (ties_cont _ m (shift_cont X) (shift_cont (X + unit a))
    (continuous_pi fun v => continuous_apply (v + X,a)) j)

theorem poles_cont (s : ℤ) : Continuous fun y : Cell → Uni N => poles a m j y X s :=
  (leg_cont X a s).comp (continuous_pi fun e : Cell => pole_cont a m j e.1)

end

/-! ## Finitely many links -/

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {T : Type}

open scoped Classical in
/-- The links of a box form a finite set. -/
def crate (lo hi : Axis → ℤ) : Finset Cell :=
  ((Finset.Icc lo hi) ×ˢ univ).filter fun e => Within lo hi e

open scoped Classical in
theorem mem_crate {lo hi : Axis → ℤ} {e : Cell} : e ∈ crate lo hi ↔ Within lo hi e := by
  rw [crate,mem_filter,mem_product,Finset.mem_Icc]
  refine ⟨fun h => h.2,fun h => ⟨⟨⟨h.1,?_⟩,mem_univ _⟩,h⟩⟩
  exact (le_add_of_nonneg_right (unit_nonneg e.2)).trans h.2

omit [IsTopologicalGroup G] in
/-- A function of the links of a box depends on finitely many links, which satisfy o if all links of
the box do. -/
theorem needs_box (R : Colour G N) {lo hi : Axis → ℤ} {o : Cell → Prop} (ho : ∀ e, Within lo hi e → o e)
    {f : (Cell → Uni N) → T} (h : ∀ y y', Same lo hi y y' → f y = f y') :
    Needs o fun x : Cell → G => f (field R x) :=
  ⟨crate lo hi,fun e he => ho e (mem_crate.mp he),fun x y k => h _ _ fun e he => by
    simp only [field,k e (mem_crate.mpr he)]⟩

end

end
end Theory.WilsonFat
