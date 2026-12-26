import math.WilsonFatStringA

/-!
# The fat string and its translate

`cable m j y X` is the fat string from X to X + 2 B^j e_0. It goes along the path `beak` from X and
then along the mirror image `rear` of such a path to the other end. So it uses only links between
its two ends (`cable_string`). The string and its translate by s e_1, whose ends are carried back
along the thick world lines `detour`, are compared with chains of four lines of level j. So their
distance is at most the sum of twelve small terms (`cable_gap`).
-/

set_option autoImplicit false

namespace Theory.WilsonFatString
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField
open Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonFat Theory.WilsonBend Theory.WilsonBeak
open Theory.WilsonCarrier Theory.WilsonAxial
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

section
variable [Extra] {N : Type} [Fintype N] [DecidableEq N] (m j s : ℕ) (y : Cell → Uni N)
  (X Z : Axis → ℤ)

/-! ## The mirror image of the path -/

/-- The mirror image of the path `beak`. It goes from X - B^j e_0 to X on the left side of X. -/
def rear : Uni N := (beak (others 1) m 0 j (reflectAlong 0 (shift X y)) 0)⁻¹

theorem rear_cont : Continuous fun y : Cell → Uni N => rear m j y X :=
  ((beak_cont _ m 0 j _).comp ((along_cont 0).comp (WilsonFat.shift_cont X))).inv

theorem rear_regauge (h : (Axis → ℤ) → Uni N) :
    rear m j (regauge h y) X = h (X - wide m ^ j • unit 0) * rear m j y X * (h X)⁻¹ := by
  have e0 : negate 0 (0 : Axis → ℤ) + X = X := by rw [negate_zero,zero_add]
  have e1 : negate 0 ((0 : Axis → ℤ) + wide m ^ j • unit 0) + X = X - wide m ^ j • unit 0 := by
    rw [zero_add,negate_smul,negate_unit_self]
    module
  rw [rear,shift_regauge,along_regauge,beak_regauge,e0,e1,rear]
  group

theorem rear_shift : rear m j (shift Z y) X = rear m j y (X + Z) := by
  rw [rear,shift_shift,rear]

/-- The mirror image of the path is as close to the line as the path in the mirrored field. -/
theorem rear_close : ‖(rear m j y X : Matrix N N ℂ) -
      (cord (others 1) m j y (X - wide m ^ j • unit 0) 0 : Matrix N N ℂ)‖ =
    ‖(beak (others 1) m 0 j (reflectAlong 0 (shift X y)) 0 : Matrix N N ℂ) -
      (cord (others 1) m j (reflectAlong 0 (shift X y)) 0 0 : Matrix N N ℂ)‖ := by
  have e : cord (others 1) m j y (X - wide m ^ j • unit 0) 0 =
      (cord (others 1) m j (reflectAlong 0 (shift X y)) 0 0)⁻¹ := by
    rw [cord_reflect_same,inv_inv,cord_shift,negate_zero]
    congr 1
    abel
  rw [e,rear,norm_inv_sub_inv]

/-! ## The string -/

/-- The fat string from X to X + 2 B^j e_0. -/
def cable : Uni N := beak (others 1) m 0 j y X * rear m j y (X + (2 * wide m ^ j) • unit 0)

theorem cable_cont : Continuous fun y : Cell → Uni N => cable m j y X := by
  unfold cable
  exact (beak_cont _ m 0 j _).mul (rear_cont m j _)

theorem cable_regauge (h : (Axis → ℤ) → Uni N) : cable m j (regauge h y) X =
    h X * cable m j y X * (h (X + (2 * wide m ^ j) • unit 0))⁻¹ := by
  have e : X + (2 * wide m ^ j) • unit 0 - wide m ^ j • unit 0 = X + wide m ^ j • unit 0 := by
    module
  rw [cable,beak_regauge,rear_regauge,e,cable]
  group

theorem cable_shift : cable m j (shift Z y) X = cable m j y (X + Z) := by
  rw [cable,beak_shift,rear_shift,cable,add_right_comm]

/-- **The string uses only links between its ends.** -/
theorem cable_string {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : Colour G N) {T : ℕ} (hT : (T:ℤ) + 1 = 2 * wide m ^ j) :
    WilsonThick.String R T 0 ((2 * wide m ^ j) • unit 0)
      fun x => (cable m j (field R x) 0 : Matrix N N ℂ) where
  cont := continuous_subtypeVal.comp ((cable_cont m j 0).comp (field_cont R))
  seen _ _ k := congrArg (fun y => (cable m j y 0 : Matrix N N ℂ)) k
  slice := by
    have ap : (1 : Axis) ≠ 0 := axis10
    let p (e : Cell) : Prop := 0 ≤ e.1 0 ∧ e.1 0 + (unit e.2 : Axis → ℤ) 0 ≤ 2 * wide m ^ j ∧
      e.1 1 = 0 ∧ e.2 ≠ 1
    have a : Needs p fun x : Cell → G => beak (others 1) m 0 j (field R x) 0 :=
      needs_box (G := G) (T := Uni N) R (fun e he => by
        have b := beak_box he
        rw [Pi.zero_apply,Pi.zero_apply,zero_add] at b
        exact b) fun y y' => beak_same (A := others 1) (m := m) (c := 0) (j := j) (X := 0) (y := y)
          (y' := y')
    have v (e : Cell) : (0:ℤ) ≤ (unit e.2 : Axis → ℤ) 0 := unit_nonneg e.2 0
    have w (e : Cell) (k : e.2 = 0) : (unit e.2 : Axis → ℤ) 0 = 1 := by simp [unit,k]
    have b : Needs (fun e => e.2 ≠ 1 ∧ e.1 1 = 0 ∧ InSlab 0 (T+1) e) fun x : Cell → G =>
        beak (others 1) m 0 j (field R x) 0 := needs_mono a fun e he => by
      obtain ⟨a,b,c,d⟩ := he
      have v := v e
      refine ⟨d,c,a,by push_cast; omega,fun k => ?_⟩
      have := w e k
      push_cast
      omega
    let q (e : Cell) : Prop := -(2 * wide m ^ j) ≤ e.1 0 ∧ e.1 0 ≤ 0 ∧ (e.2 = 0 → e.1 0 < 0) ∧
      e.1 1 = 0 ∧ e.2 ≠ 1
    have c : Needs q fun x : Cell → G => beak (others 1) m 0 j (field R (reflectAlong 0 x)) 0 :=
      needs_along a 0 fun e he => by
        obtain ⟨a,b,c,d⟩ := he
        have v := v e
        have e1 : (glass 0 e).1 1 = e.1 1 := by simp [glass,ap]
        have e0 : (glass 0 e).1 0 = if e.2 = 0 then -(e.1 0) - 1 else -(e.1 0) := by simp [glass]
        have e2 : (glass 0 e).2 = e.2 := rfl
        change _ ≤ (glass 0 e).1 0 ∧ (glass 0 e).1 0 ≤ 0 ∧
          ((glass 0 e).2 = 0 → (glass 0 e).1 0 < 0) ∧ (glass 0 e).1 1 = 0 ∧ (glass 0 e).2 ≠ 1
        rw [e0,e1,e2]
        by_cases k : e.2 = 0
        · have := w e k
          rw [ite_eq_left k]
          exact ⟨by omega,by omega,fun _ => by omega,c,d⟩
        · rw [ite_eq_right k]
          exact ⟨by omega,by omega,fun l => absurd l k,c,d⟩
    have d : Needs (fun e => e.2 ≠ 1 ∧ e.1 1 = 0 ∧ InSlab 0 (T+1) e) fun x : Cell → G =>
        beak (others 1) m 0 j (field R (reflectAlong 0 (shift ((2 * wide m ^ j) • unit 0) x))) 0 :=
      needs_shift c _ fun e he => by
        obtain ⟨a,b,c,d,f⟩ := he
        have e0 : (e.1 + (2 * wide m ^ j) • unit 0 : Axis → ℤ) 0 = e.1 0 + 2 * wide m ^ j := by
          simp [unit]
        have e1 : (e.1 + (2 * wide m ^ j) • unit 0 : Axis → ℤ) 1 = e.1 1 := by simp [unit,ap]
        unfold InSlab
        dsimp only
        rw [e0,e1]
        refine ⟨f,d,by omega,by push_cast; omega,fun k => ?_⟩
        have := c k
        push_cast
        omega
    obtain ⟨t,ht,use⟩ := needs_two b d fun u v => ((u * v⁻¹ : Uni N) : Matrix N N ℂ)
    refine ⟨t,ht,fun x x' l => ?_⟩
    have k := use x x' l
    simp only [field_reflect,field_shift] at k
    simpa only [cable,rear,zero_add] using k
  gauge k x := by
    rw [field_regauge,cable_regauge,zero_add]
    rfl

end

/-! ## Chains of four paths -/

section
variable {N : Type} [Fintype N] [DecidableEq N]

/-- The product of four unitary matrices. -/
def quad (a : Fin 4 → Uni N) : Uni N := a 0 * a 1 * a 2 * a 3

theorem quad_close (a w : Fin 4 → Uni N) : ‖(quad a : Matrix N N ℂ) - (quad w : Matrix N N ℂ)‖ ≤
    ∑ i, ‖(a i : Matrix N N ℂ) - (w i : Matrix N N ℂ)‖ := by
  have h1 := norm_mul_sub_mul (a 0) (a 1) (w 0) (w 1)
  have h2 := norm_mul_sub_mul (a 0 * a 1) (a 2) (w 0 * w 1) (w 2)
  have h3 := norm_mul_sub_mul (a 0 * a 1 * a 2) (a 3) (w 0 * w 1 * w 2) (w 3)
  rw [Fin.sum_univ_four]
  exact h3.trans (add_le_add_left (h2.trans (add_le_add_left h1 _)) _)

/-- **Two chains are compared step by step.** The chain a is close to w, and b is close to z. The
steps of w and z are related by the transports p. -/
theorem quad_gap (a b w z : Fin 4 → Uni N) (p : ℕ → Uni N) :
    ‖(quad a : Matrix N N ℂ) - (p 0 * quad b * (p 4)⁻¹ : Uni N)‖ ≤
      ∑ i, ‖(a i : Matrix N N ℂ) - (w i : Matrix N N ℂ)‖ +
        ∑ i : Fin 4, ‖(w i : Matrix N N ℂ) - (p i * z i * (p (i+1))⁻¹ : Uni N)‖ +
          ∑ i, ‖(b i : Matrix N N ℂ) - (z i : Matrix N N ℂ)‖ := by
  have e : p 0 * quad z * (p 4)⁻¹ = quad fun i : Fin 4 => p i * z i * (p (i+1))⁻¹ := by
    change p 0 * (z 0 * z 1 * z 2 * z 3) * (p 4)⁻¹ = p 0 * z 0 * (p 1)⁻¹ * (p 1 * z 1 * (p 2)⁻¹) *
      (p 2 * z 2 * (p 3)⁻¹) * (p 3 * z 3 * (p 4)⁻¹)
    group
  have h1 := quad_close a w
  have h2 := quad_close w fun i : Fin 4 => p i * z i * (p (i+1))⁻¹
  have h3 := quad_close b z
  rw [← e] at h2
  have h4 : ‖((p 0 * quad z * (p 4)⁻¹ : Uni N) : Matrix N N ℂ) - (p 0 * quad b * (p 4)⁻¹ : Uni N)‖ =
      ‖(quad b : Matrix N N ℂ) - (quad z : Matrix N N ℂ)‖ := by
    rw [WilsonBend.dist_mul_right,WilsonBend.dist_mul_left,norm_sub_rev]
  refine (dist_tri _ (p 0 * quad z * (p 4)⁻¹) _).trans (add_le_add ?_ (h4.trans_le h3))
  exact (dist_tri _ (quad w) _).trans (add_le_add h1 h2)

end

/-! ## The string and its translate -/

section
variable [Extra] {N : Type} [Fintype N] [DecidableEq N] (m j s : ℕ) (y : Cell → Uni N)

/-- The four paths from Z - B^j e_0 to Z + 3 B^j e_0. The two in the middle form the string. -/
def limb (Z : Axis → ℤ) : Fin 4 → Uni N :=
  ![rear m j y Z,beak (others 1) m 0 j y Z,rear m j y (Z + (2 * wide m ^ j) • unit 0),
    beak (others 1) m 0 j y (Z + (2 * wide m ^ j) • unit 0)]

/-- The start of the path number i for Z = 0. -/
def stop (i : ℕ) : Axis → ℤ := (((i:ℤ) - 1) * wide m ^ j) • unit 0

theorem quad_limb (Z : Axis → ℤ) : quad (limb m j y Z) =
    rear m j y Z * cable m j y Z * beak (others 1) m 0 j y (Z + (2 * wide m ^ j) • unit 0) := by
  change rear m j y Z * beak (others 1) m 0 j y Z * rear m j y (Z + (2 * wide m ^ j) • unit 0) *
    beak (others 1) m 0 j y (Z + (2 * wide m ^ j) • unit 0) = _
  rw [cable]
  group

/-- The transport at the left end of the string. -/
theorem detour_mirror : detour m j s (reflectAlong 0 y) 0 = (rear m j y 0)⁻¹ *
    poles 1 m j y (-(wide m ^ j • unit 0)) s * rear m j y ((s:ℤ) • unit 1) := by
  have ap : (1 : Axis) ≠ 0 := axis10
  have e1 : beak (others 1) m 0 j (reflectAlong 0 y) 0 = (rear m j y 0)⁻¹ := by
    rw [rear,inv_inv,WilsonFat.shift_zero]
  have e2 : beak (others 1) m 0 j (reflectAlong 0 y) (0 + (s:ℤ) • unit 1) =
      (rear m j y ((s:ℤ) • unit 1))⁻¹ := by
    rw [rear,inv_inv,← beak_shift,WilsonFat.shift_reflect,negate_smul,negate_unit ap]
  rw [detour,e1,e2,poles_reflect_other _ _ _ _ ap,zero_add,negate_smul,negate_unit_self,inv_inv,
    smul_neg]

/-- **The distance of the string and its translate**, whose ends are carried back along the thick
world lines. -/
theorem cable_gap : ‖(cable m j y 0 : Matrix N N ℂ) - (detour m j s (reflectAlong 0 y) 0 *
      cable m j y ((s:ℤ) • unit 1) * (detour m j s y ((2 * wide m ^ j) • unit 0))⁻¹ : Uni N)‖ ≤
    ∑ i : Fin 4, ‖(limb m j y 0 i : Matrix N N ℂ) -
        (cord (others 1) m j y (stop m j i + 0) 0 : Matrix N N ℂ)‖ +
      ∑ i : Fin 4, ‖(cord (others 1) m j y (stop m j i + 0) 0 : Matrix N N ℂ) -
          (poles 1 m j y (stop m j i) s * cord (others 1) m j y (stop m j i + (s:ℤ) • unit 1) 0 *
            (poles 1 m j y (stop m j (i+1)) s)⁻¹ : Uni N)‖ +
        ∑ i : Fin 4, ‖(limb m j y ((s:ℤ) • unit 1) i : Matrix N N ℂ) -
          (cord (others 1) m j y (stop m j i + (s:ℤ) • unit 1) 0 : Matrix N N ℂ)‖ := by
  have k := quad_gap (limb m j y 0) (limb m j y ((s:ℤ) • unit 1))
    (fun i => cord (others 1) m j y (stop m j i + 0) 0)
    (fun i => cord (others 1) m j y (stop m j i + (s:ℤ) • unit 1) 0)
    (fun i => poles 1 m j y (stop m j i) s)
  refine Eq.trans_le ?_ k
  have p0 : stop m j 0 = -(wide m ^ j • unit 0) := by
    unfold stop
    push_cast
    module
  have p4 : stop m j 4 = (2 * wide m ^ j) • unit 0 + wide m ^ j • unit 0 := by
    unfold stop
    push_cast
    module
  let b := rear m j y 0
  let c := beak (others 1) m 0 j y ((2 * wide m ^ j) • unit 0)
  rw [← WilsonBend.dist_mul_left b,← WilsonBend.dist_mul_right c,quad_limb,quad_limb,
    detour_mirror,p0,p4,zero_add,detour,add_comm ((s:ℤ) • unit 1) ((2 * wide m ^ j) • unit 0)]
  congr 3
  simp only [b,c]
  group

end

end
end Theory.WilsonFatString
