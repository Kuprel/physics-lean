import math.WilsonBeak
import math.WilsonThick
import math.WilsonCarrier

/-!
# The thick world lines of the ends of a fat string

`detour m j s y X` is a transport from X to X + s e_1. It first goes along the path `beak` to
X + B^j e_0, then s steps along the poles of level j, and then back. It depends only on links with
x_0 ≥ X_0 between the two slices, and the reflection of the slab maps it to its inverse. So it is a
rail in the sense of `WilsonThick` (`detour_rail`). Its mirror image at x_0 = 0 is a rail on the
other side (`rail_mirror`).
-/

set_option autoImplicit false

namespace Theory.WilsonFatString
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField
open Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonFat Theory.WilsonBend Theory.WilsonBeak
open Theory.WilsonCarrier Theory.WilsonAxial
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

/-! ## Reflections -/

section
variable [Extra] {H T : Type} [Group H]

theorem negate_swap (a b : Axis) (v : Axis → ℤ) :
    negate a (negate b v) = negate b (negate a v) := by
  funext i
  simp only [negate_apply]
  split_ifs <;> rfl

theorem along_regauge (a : Axis) (g : (Axis → ℤ) → H) (x : Cell → H) :
    reflectAlong a (regauge g x) = regauge (fun v => g (negate a v)) (reflectAlong a x) := by
  funext ⟨v,c⟩
  by_cases h : c = a
  · subst h
    have e : negate c (v + unit c) + unit c = negate c v := by
      rw [negate_add,negate_unit_self,neg_add_cancel_right]
    rw [reflect_same,regauge_apply,regauge_apply,reflect_same]
    dsimp only
    rw [e]
    group
  · rw [reflect_other _ h,regauge_apply,regauge_apply,reflect_other _ h]
    dsimp only
    rw [negate_add,negate_unit h]

/-- The reflections of two axes commute. -/
theorem along_swap {a b : Axis} (k : a ≠ b) (x : Cell → H) :
    reflectAlong a (reflectAlong b x) = reflectAlong b (reflectAlong a x) := by
  have key {a b : Axis} (k : a ≠ b) (v : Axis → ℤ) :
      reflectAlong a (reflectAlong b x) (v,a) = reflectAlong b (reflectAlong a x) (v,a) := by
    rw [reflect_same,reflect_other _ k,reflect_other _ k,reflect_same,negate_swap,negate_add b,
      negate_unit k]
  funext ⟨v,c⟩
  by_cases h : c = a
  · subst h
    exact key k v
  by_cases h' : c = b
  · subst h'
    exact (key k.symm v).symm
  rw [reflect_other _ h,reflect_other _ h',reflect_other _ h',reflect_other _ h,negate_swap]

/-- The link which is read after the reflection of the axis a. -/
def glass (a : Axis) (e : Cell) : Cell :=
  (Function.update e.1 a (if e.2 = a then -(e.1 a) - 1 else -(e.1 a)),e.2)

theorem along_glass (a : Axis) (x : Cell → H) (e : Cell) :
    reflectAlong a x e = if e.2 = a then (x (glass a e))⁻¹ else x (glass a e) := by
  unfold reflectAlong glass
  split_ifs <;> rfl

theorem needs_along {p q : Cell → Prop} {f : (Cell → H) → T} (h : Needs p f) (a : Axis)
    (k : ∀ e, p e → q (glass a e)) : Needs q fun x => f (reflectAlong a x) := by
  classical
  obtain ⟨s,hs,use⟩ := h
  refine ⟨s.image (glass a),fun e he => ?_,fun x y u => use _ _ fun e he => ?_⟩
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact k i (hs i hi)
  · rw [along_glass,along_glass,u _ (mem_image_of_mem _ he)]

end

/-! ## The transport around the end -/

section
variable [Extra] {N : Type} [Fintype N] [DecidableEq N] (m j s : ℕ) (y : Cell → Uni N)
  (X Z : Axis → ℤ)

/-- The transport from X to X + s e_1 along the path `beak` and the fat poles at its end. -/
def detour : Uni N :=
  beak (others 1) m 0 j y X * poles 1 m j y (X + wide m ^ j • unit 0) s *
    (beak (others 1) m 0 j y (X + (s:ℤ) • unit 1))⁻¹

theorem detour_cont : Continuous fun y : Cell → Uni N => detour m j s y X := by
  unfold detour
  exact ((beak_cont _ m 0 j _).mul (poles_cont 1 m j _ _)).mul (beak_cont _ m 0 j _).inv

theorem detour_regauge (h : (Axis → ℤ) → Uni N) :
    detour m j s (regauge h y) X = h X * detour m j s y X * (h (X + (s:ℤ) • unit 1))⁻¹ := by
  simp only [detour,beak_regauge,poles_regauge,add_right_comm X (wide m ^ j • unit 0)]
  group

theorem detour_shift : detour m j s (shift Z y) X = detour m j s y (X + Z) := by
  simp only [detour,beak_shift,poles_shift,add_right_comm _ _ Z]

variable {X} in
theorem negate_fixed {a : Axis} (h : X a = 0) : negate a X = X := by
  funext i
  rw [negate_apply]
  split_ifs with k
  · subst k; rw [h,neg_zero]
  · rfl

variable {X} in
/-- The reflection of the slab maps the transport to its inverse. -/
theorem detour_turn (h : X 1 = 0) : detour m j s (turnSlab 1 s y) X = (detour m j s y X)⁻¹ := by
  have ap : (0 : Axis) ≠ 1 := axis10.symm
  have e0 : negate 1 X = X := negate_fixed h
  have e1 : negate 1 (X + (s:ℤ) • unit 1) + s • unit 1 = X := by
    rw [negate_add,negate_smul,negate_unit_self,e0,← natCast_zsmul (unit 1) s]
    module
  have e2 : negate 1 (X + wide m ^ j • unit 0) = X + wide m ^ j • unit 0 := by
    rw [negate_add,negate_smul,negate_unit ap,e0]
  have e3 : X + wide m ^ j • unit 0 + s • unit 1 - (s:ℤ) • unit 1 = X + wide m ^ j • unit 0 := by
    rw [natCast_zsmul,add_sub_cancel_right]
  rw [detour,turnSlab,beak_reflect _ _ _ _ _ ap,beak_reflect _ _ _ _ _ ap,poles_reflect_same,
    beak_shift,beak_shift,poles_shift,e0,e1,e2,poles_neg,e3,detour,natCast_zsmul]
  group

/-! ## The links of the transport -/

variable {m j s X} in
/-- The links of the path `beak` between the slices. -/
theorem beak_box {e : Cell} (h : Within (nose (others 1) m 0 j X) (brow (others 1) m 0 j X) e) :
    X 0 ≤ e.1 0 ∧ e.1 0 + (unit e.2 : Axis → ℤ) 0 ≤ X 0 + 2 * wide m ^ j ∧ e.1 1 = X 1 ∧
      e.2 ≠ 1 := by
  have ap : (1 : Axis) ≠ 0 := axis10
  have a0 := h.1 0
  have a1 := h.1 1
  have b0 := h.2 0
  have b1 := h.2 1
  have s0 := span_nonneg m j
  have s1 := span_eq m j
  have r1 : rad (others 1) (span m j) 1 = 0 := by simp [rad,others]
  have r0 : rad (others 1) (span m j) 0 ≤ span m j := by
    unfold rad
    split_ifs <;> omega
  have u0 : (unit 0 : Axis → ℤ) 0 = 1 := by simp [unit]
  have u1 : (unit 0 : Axis → ℤ) 1 = 0 := by simp [unit,ap]
  have v1 : (0:ℤ) ≤ (unit e.2 : Axis → ℤ) 1 := unit_nonneg e.2 1
  simp only [nose,Function.update_self,Function.update_of_ne ap,Pi.sub_apply,r1] at a0 a1
  simp only [brow,Pi.add_apply,Pi.smul_apply,smul_eq_mul,u0,u1,r1] at b0 b1
  refine ⟨a0,by omega,by omega,fun k => ?_⟩
  have w : (unit e.2 : Axis → ℤ) 1 = 1 := by simp [unit,k]
  omega

variable {m j s X} in
/-- The links of the poles at the far end of the path. -/
theorem poles_box {e : Cell} (h : Within
      (X + wide m ^ j • unit 0 + min 0 (s:ℤ) • unit 1 - rad (others 1) (span m j))
      (X + wide m ^ j • unit 0 + max 0 (s:ℤ) • unit 1 + rad (others 1) (span m j)) e) :
    X 0 ≤ e.1 0 ∧ X 1 ≤ e.1 1 ∧ e.1 1 + (unit e.2 : Axis → ℤ) 1 ≤ X 1 + s := by
  have ap : (1 : Axis) ≠ 0 := axis10
  have a0 := h.1 0
  have a1 := h.1 1
  have b1 := h.2 1
  have s0 := span_nonneg m j
  have s1 := span_eq m j
  have r1 : rad (others 1) (span m j) 1 = 0 := by simp [rad,others]
  have r0 : rad (others 1) (span m j) 0 ≤ span m j := by
    unfold rad
    split_ifs <;> omega
  have u0 : (unit 0 : Axis → ℤ) 0 = 1 := by simp [unit]
  have u1 : (unit 0 : Axis → ℤ) 1 = 0 := by simp [unit,ap]
  have w0 : (unit 1 : Axis → ℤ) 0 = 0 := by simp [unit,ap.symm]
  have w1 : (unit 1 : Axis → ℤ) 1 = 1 := by simp [unit]
  have n0 : (0:ℤ) ≤ s := Nat.cast_nonneg s
  rw [min_eq_left n0] at a0 a1
  rw [max_eq_right n0] at b1
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,u0,u1,w0,w1,r1] at a0 a1 b1
  exact ⟨by omega,by omega,by omega⟩

variable {X} in
theorem detour_needs {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : Colour G N) (h : X 1 = 0) :
    Needs (fun e => X 0 ≤ e.1 0 ∧ InSlab 1 s e) fun x : Cell → G => detour m j s (field R x) X := by
  have ap : (1 : Axis) ≠ 0 := axis10
  have n0 : (0:ℤ) ≤ s := Nat.cast_nonneg s
  have w0 : (X + (s:ℤ) • unit 1 : Axis → ℤ) 0 = X 0 := by simp [unit,ap.symm]
  have w1 : (X + (s:ℤ) • unit 1 : Axis → ℤ) 1 = s := by simp [unit,h]
  have a := needs_box (G := G) (T := Uni N) R
    (o := fun e : Cell => X 0 ≤ e.1 0 ∧ InSlab 1 s e) (fun e he => by
      obtain ⟨a,_,b,c⟩ := beak_box he
      exact ⟨a,by omega,by omega,fun k => absurd k c⟩)
    fun y y' => beak_same (A := others 1) (m := m) (c := 0) (j := j) (X := X) (y := y) (y' := y')
  have b := needs_box (G := G) (T := Uni N) R
    (o := fun e : Cell => X 0 ≤ e.1 0 ∧ InSlab 1 s e) (fun e he => by
      obtain ⟨a,b,c⟩ := poles_box he
      have v := unit_nonneg e.2 1
      rw [h,zero_add] at c
      refine ⟨a,by omega,(le_add_of_nonneg_right v).trans c,fun k => ?_⟩
      have w : (unit e.2 : Axis → ℤ) 1 = 1 := by simp [unit,k]
      omega)
    fun y y' => poles_same (a := 1) (m := m) (j := j) (s := s) (X := X + wide m ^ j • unit 0)
      (y := y) (y' := y')
  have c := needs_box (G := G) (T := Uni N) R
    (o := fun e : Cell => X 0 ≤ e.1 0 ∧ InSlab 1 s e) (fun e he => by
      obtain ⟨a,_,b,c⟩ := beak_box he
      rw [w0] at a
      rw [w1] at b
      exact ⟨a,by omega,by omega,fun k => absurd k c⟩)
    fun y y' => beak_same (A := others 1) (m := m) (c := 0) (j := j) (X := X + (s:ℤ) • unit 1)
      (y := y) (y' := y')
  exact needs_two (needs_two a b fun u v => u * v) c fun u v => u * v⁻¹

variable {X} in
/-- **The transport is a rail.** -/
theorem detour_rail {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : Colour G N) (h : X 1 = 0) :
    WilsonThick.Rail R s X (fun e => X 0 ≤ e.1 0) fun x => detour m j s (field R x) X where
  cont := (detour_cont m j s X).comp (field_cont R)
  seen _ _ k := congrArg (fun y => detour m j s y X) k
  slab := detour_needs m j s R h
  gauge k x := by
    rw [field_regauge,detour_regauge,natCast_zsmul]
  turn x := by
    rw [field_turnSlab,detour_turn m j s _ h]

end

/-- **The mirror image of a rail at the origin.** -/
theorem rail_mirror [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Fintype N] [DecidableEq N] {R : Colour G N} {r : ℕ} {V : (Cell → G) → Uni N}
    (k : WilsonThick.Rail R r 0 (fun e => 0 ≤ e.1 0) V) :
    WilsonThick.Rail R r 0 (fun e => e.1 0 ≤ 0 ∧ (e.2 = 0 → e.1 0 < 0))
      fun x => V (reflectAlong 0 x) where
  cont := k.cont.comp (along_cont 0)
  seen x y l := k.seen _ _ (by rw [field_reflect,field_reflect,l])
  slab := needs_along k.slab 0 fun e he => by
    have ap : (1 : Axis) ≠ 0 := axis10
    obtain ⟨a,b⟩ := he
    have e1 : (glass 0 e).1 1 = e.1 1 := by simp [glass,ap]
    have e0 : (glass 0 e).1 0 = if e.2 = 0 then -(e.1 0) - 1 else -(e.1 0) := by
      simp [glass]
    have e2 : (glass 0 e).2 = e.2 := rfl
    unfold InSlab
    rw [e0,e1,e2]
    refine ⟨⟨?_,fun n => ?_⟩,b⟩
    · split_ifs <;> omega
    · rw [ite_eq_left n]; omega
  gauge g x := by
    have ap : (1 : Axis) ≠ 0 := axis10
    have e : negate 0 (0 + r • unit 1 : Axis → ℤ) = 0 + r • unit 1 := by
      rw [negate_add,negate_zero,← natCast_zsmul,negate_smul,negate_unit ap]
    rw [along_regauge,k.gauge,e,negate_zero]
  turn x := by
    have ap : (0 : Axis) ≠ 1 := axis10.symm
    have e : reflectAlong 0 (turnSlab 1 r x) = turnSlab 1 r (reflectAlong 0 x) := by
      rw [turnSlab,turnSlab,along_swap ap,WilsonFat.shift_reflect,← natCast_zsmul,negate_smul,
        negate_unit ap.symm]
    rw [e,k.turn]

end
end Theory.WilsonFatString
