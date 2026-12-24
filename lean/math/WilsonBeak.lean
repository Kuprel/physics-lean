import math.WilsonFoldChain
import math.WilsonBend
import math.WilsonBeakA

/-!
# Paths which become fatter with the distance

`beak A m c j y X` is a path from X to X + B^j e_c. It starts with one link, and at the distance B^i
from X it uses lines of level i. So it depends only on links on one side of X (`beak_cone`). It is
close to the line of level j if the loops of all lower levels are close to 1 (`Limit.beak_small`),
because a line of level i+1 is close to the straight chain of its lines of level i.
-/

set_option autoImplicit false

namespace Theory.WilsonBeak
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField
open Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonFat Theory.WilsonBend Theory.WilsonFoldChain
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

/-- The path from X to X + B^j e_c which uses at each distance the fattest possible lines. -/
def beak (A : Finset Axis) (m : ℕ) (c : Axis) : ℕ → (Cell → Uni N) → (Axis → ℤ) → Uni N
  | 0,y,X => y (X,c)
  | j+1,y,X => beak A m c j y X * leg (knits A m j (shift X y)) (unit c) c (2*m)

section
variable (A : Finset Axis) (m : ℕ) (c : Axis) (j : ℕ) (y : Cell → Uni N) (X Z : Axis → ℤ)

/-! ## Symmetries -/

theorem beak_cont : Continuous fun y : Cell → Uni N => beak A m c j y X := by
  induction j with
  | zero => exact continuous_apply _
  | succ j ih =>
    exact ih.mul ((leg_cont _ c _).comp ((knits_cont A m j).comp (WilsonFat.shift_cont X)))

theorem beak_regauge (h : (Axis → ℤ) → Uni N) :
    beak A m c j (regauge h y) X = h X * beak A m c j y X * (h (X + wide m ^ j • unit c))⁻¹ := by
  induction j with
  | zero => rw [beak,regauge_apply,beak,pow_zero,one_smul]
  | succ j ih =>
    have e : wide m ^ j • ((unit c : Axis → ℤ) + (2*m : ℤ) • unit c) + X =
        X + wide m ^ (j+1) • unit c := by
      rw [pow_succ,show wide m = 2*m+1 from rfl]
      module
    rw [beak,ih,shift_regauge,knits_regauge,leg_regauge,beak,e,add_comm (wide m ^ j • unit c) X]
    group

theorem beak_shift : beak A m c j (shift Z y) X = beak A m c j y (X + Z) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [beak,ih,shift_shift,beak]

variable {c} in
/-- The reflection of another axis. -/
theorem beak_reflect {b : Axis} (k : c ≠ b) :
    beak A m c j (reflectAlong b y) X = beak A m c j y (negate b X) := by
  induction j with
  | zero => exact reflect_other _ k _
  | succ j ih =>
    rw [beak,ih,WilsonFat.shift_reflect,knits_reflect,leg_reflect_other _ k,negate_unit k,beak]

/-! ## The links of the path -/

/-- The lower end of the box of links on which the path depends. In the direction c it is X. -/
def nose : Axis → ℤ := Function.update (X - rad A (span m j)) c (X c)

/-- The upper end of this box. -/
def brow : Axis → ℤ := X + wide m ^ j • unit c + rad A (span m j)

omit [Extra] in
theorem span_mono : span m j ≤ span m (j+1) :=
  le_add_of_nonneg_right (mul_nonneg (pow_pos (wide_pos m) j).le (Nat.cast_nonneg m))

theorem rad_mono {r s : ℤ} (h : r ≤ s) (i : Axis) : rad A r i ≤ rad A s i := by
  unfold rad
  split_ifs
  · exact h
  · exact le_rfl

theorem nose_mono : nose A m c (j+1) X ≤ nose A m c j X := fun i => by
  have a := rad_mono A (span_mono m j) i
  by_cases k : i = c
  · subst k; simp [nose]
  · simp only [nose,Function.update_of_ne k,Pi.sub_apply]
    omega

theorem brow_mono : brow A m c j X ≤ brow A m c (j+1) X := fun i => by
  have a := rad_mono A (span_mono m j) i
  have b := unit_nonneg c i
  have p := (pow_pos (wide_pos m) j).le
  have q : wide m ^ j ≤ wide m ^ (j+1) :=
    pow_le_pow_right₀ (by have := wide_pos m; omega) (Nat.le_succ j)
  simp only [brow,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right q b) _) a

variable {A m c j X} in
/-- **The path depends only on links on one side of X.** -/
theorem beak_same {y y' : Cell → Uni N} (h : Same (nose A m c j X) (brow A m c j X) y y') :
    beak A m c j y X = beak A m c j y' X := by
  induction j with
  | zero =>
    have r0 (i : Axis) : rad A 0 i = 0 := by simp [rad]
    refine h (X,c) ⟨fun i => ?_,fun i => ?_⟩
    · by_cases k : i = c
      · subst k; simp [nose]
      · simp [nose,k,span,r0]
    · simp [brow,span,r0]
  | succ j ih =>
    have p : 0 < wide m ^ j := pow_pos (wide_pos m) j
    have s0 := span_nonneg m j
    have s1 := span_eq m j
    have w : wide m ^ (j+1) = wide m ^ j * (2*m+1) := pow_succ _ _
    rw [beak,beak,ih (h.mono (nose_mono A m c j X) (brow_mono A m c j X))]
    refine congrArg (_ * ·) ?_
    have key : Same (unit c) (unit c + ((2*m : ℕ) : ℤ) • unit c) (knits A m j (shift X y))
        (knits A m j (shift X y')) := fun e he => by
      refine knits_same ((Same.shift h X).mono (fun i => ?_) fun i => ?_)
      · have a := he.1 i
        have r := rad_mono A (span_mono m j) i
        have r' : rad A (span m j) i ≤ span m j := by
          unfold rad
          split_ifs <;> omega
        simp only [low,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        by_cases k : i = c
        · subst k
          have u : (unit i : Axis → ℤ) i = 1 := by simp [unit]
          rw [u] at a
          simp only [nose,Function.update_self]
          nlinarith only [a,p,s0,s1,r']
        · have u : (unit c : Axis → ℤ) i = 0 := by simp [unit,k]
          rw [u] at a
          simp only [nose,Function.update_of_ne k,Pi.sub_apply]
          nlinarith only [a,p,r]
      · have a := he.2 i
        have r := rad_mono A (span_mono m j) i
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at a
        push_cast at a
        simp only [high,brow,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,w]
        have b := mul_le_mul_of_nonneg_left a p.le
        linarith only [b,r]
    have g := leg_ahead key le_rfl (2*m) le_rfl
    push_cast at g
    exact g

end

theorem beak_cone (A : Finset Axis) (m : ℕ) (c : Axis) (j : ℕ) :
    Cone (N := N) c (wide m ^ j) (beak A m c j) where
  cont := beak_cont A m c j
  gauge h y X := beak_regauge A m c j y X h
  move Z y X := beak_shift A m c j y X Z
  half X := ⟨nose A m c j X,brow A m c j X,by simp [nose],fun _ _ h => beak_same h⟩

/-! ## The distance from the lines -/

/-- One level more. The line of level j+1 is close to the straight chain of lines of level j. -/
theorem beak_step {A : Finset Axis} {c : Axis} (hc : c ∈ A) (m j : ℕ) (y : Cell → Uni N)
    (X : Axis → ℤ) :
    ‖(beak A m c (j+1) y X : Matrix N N ℂ) - (cord A m (j+1) y X c : Matrix N N ℂ)‖ ≤
      ‖(beak A m c j y X : Matrix N N ℂ) - (cord A m j y X c : Matrix N N ℂ)‖ +
        (2*m+1) * (Fintype.card Axis * (2 * (3*m+1) * crimp A m (knits A m j (shift X y)))) := by
  let x := knits A m j (shift X y)
  have k := knit_flat (crimp_nonneg A m x) (crimp_flat A m x) hc
  have e : leg x 0 c (wide m) = cord A m j y X c * leg x (unit c) c (2*m) := by
    have a := leg_add x 0 c 1 (2*m)
    rw [leg_one,one_smul,zero_add] at a
    rw [show wide m = 1 + 2*m from add_comm _ _,a]
    rfl
  rw [e] at k
  refine (dist_tri _ (cord A m j y X c * leg x (unit c) c (2*m)) _).trans (add_le_add ?_ ?_)
  · exact (WilsonBend.dist_mul_right _ _ _).le
  · rw [norm_sub_rev]
    exact k

/-- The constant of the bound. -/
def fee (m : ℕ) : ℝ := (2*m+1) * (Fintype.card Axis * (2 * (3*m+1) * tally m))

theorem fee_pos (m : ℕ) : 0 < fee m := by
  have a := tally_pos m
  have b : (0:ℝ) < Fintype.card Axis := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Axis)
  unfold fee
  positivity

/-- The paths are close to the lines. The constant depends only on m and on the dimension. -/
theorem _root_.Theory.WilsonVacuum.Limit.beak_small (m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {N : Type} [Fintype N] [DecidableEq N] {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [Nonempty N] {R : Colour G N} {ν : Measure G}
    [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)},
    Limit R ν β P → ∀ {A : Finset Axis} {c : Axis}, c ∈ A → ∀ {j q : ℕ}, 1 ≤ q → ∀ {δ : ℕ → ℝ},
    (∀ i < j, ∀ c ∈ A, ∀ c' ∈ A,
      Small P q (fun x => bend (knits A m i (field R x)) 0 c c') (δ i)) → ∀ X : Axis → ℤ,
    Small P q (fun x => (beak A m c j (field R x) X : Matrix N N ℂ) -
      (cord A m j (field R x) X c : Matrix N N ℂ)) (C * ∑ i ∈ range j, δ i) := by
  refine ⟨fee m,fee_pos m,?_⟩
  intro N _ _ G _ _ _ _ _ _ _ _ _ R ν _ _ β P h A c hc j q hq δ hb X
  have := h.prob
  induction j with
  | zero =>
    rw [range_zero,sum_empty,mul_zero]
    refine Small.zero.of_eq fun x => ?_
    rw [cord_zero,beak,sub_self]
  | succ j ih =>
    have a := ih fun i hi => hb i (hi.trans (Nat.lt_succ_self j))
    have d0 : 0 ≤ δ j := (hb j (Nat.lt_succ_self j) c hc c hc).nonneg
    have r := h.crimp_small hq d0 (hb j (Nat.lt_succ_self j)) X
    have c0 : (0:ℝ) ≤ (2*m+1) * (Fintype.card Axis * (2 * (3*m+1))) := by positivity
    have s := (a.norm.add hq (r.const_mul c0)).mono (B := fee m * ∑ i ∈ range (j+1), δ i) (by
      rw [sum_range_succ,mul_add,fee]
      exact le_of_eq (by ring))
    refine s.of_le (cont_int P ?_).aestronglyMeasurable fun x => ?_
    · exact (continuous_subtype_val.comp ((beak_cont A m c (j+1) X).comp (field_cont R))).sub
        (continuous_subtype_val.comp ((cord_cont A c m (j+1) X).comp (field_cont R)))
    · refine (beak_step hc m j (field R x) X).trans (le_of_eq ?_)
      ring

end
end Theory.WilsonBeak
