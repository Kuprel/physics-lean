import math.WilsonSlack
import math.WilsonFoldChain
import math.WilsonBend

/-!
# Lines of type a and symmetric lines: definitions and symmetries

For an axis a the lines of level j average over the directions different from a. The lines
`frame a m j y X c` extend them to all directions: in the direction a the line is a product of
poles, and in the other directions it is an average over the position along a. The lines
`cord univ m j` average over all directions at each level. Both families agree up to a change of
gauge `spin a m j` and up to an error of the second order. This module contains the definitions,
the behaviour under gauge transformations, translations and reflections, and the continuity.
-/

set_option autoImplicit false

namespace Theory.WilsonTwist
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonFat
open Theory.WilsonFoldChain Theory.WilsonSlack
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

/-- The positions along the axis at level j: |s| ≤ (B^j-1)/2. -/
def stretch (m j : ℕ) : Finset ℤ := Finset.Icc (-span m j) (span m j)

/-- The lines of type a in all directions. -/
def frame (a : Axis) (m j : ℕ) (y : Cell → Uni N) (X : Axis → ℤ) (c : Axis) : Uni N :=
  if c = a then poles a m j y X (wide m ^ j) else
    mid (stretch m j) 0 fun s => poles a m j y X s * cord (others a) m j y (X + s • unit a) c *
      (poles a m j y (X + wide m ^ j • unit c) s)⁻¹

/-- The change of gauge between the lines of type a and the symmetric lines. -/
def spin (a : Axis) (m : ℕ) : ℕ → (Cell → Uni N) → (Axis → ℤ) → Uni N
  | 0,_,_ => 1
  | j+1,y,X => mid (brick univ m ×ˢ stretch m j) (0,0) fun i =>
      poles a m (j+1) y X (wide m ^ j * i.1 a + i.2) *
        trail a m j y (X + (wide m ^ j * i.1 a + i.2) • unit a) (Function.update i.1 a 0) *
        (poles a m j y (X + wide m ^ j • i.1) i.2)⁻¹ * spin a m j y (X + wide m ^ j • i.1) *
        (way (knits univ m j (shift X y)) 0 i.1)⁻¹

/-- The lines of type a in the gauge of the symmetric lines. -/
def twist (a : Axis) (m j : ℕ) (c : Axis) (y : Cell → Uni N) (X : Axis → ℤ) : Uni N :=
  (spin a m j y X)⁻¹ * frame a m j y X c * spin a m j y (X + wide m ^ j • unit c)

/-- The symmetric lines. -/
def hub (m j : ℕ) (c : Axis) (y : Cell → Uni N) (X : Axis → ℤ) : Uni N := cord univ m j y X c

end
end Theory.WilsonTwist

namespace Theory.WilsonTwistStep
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonFat
open Theory.WilsonFoldChain Theory.WilsonSlack Theory.WilsonTwist
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

/-! ## Sites -/

/-- A site of the finer lattice, reached first along the axis a and then in the slice. -/
theorem split_site (a : Axis) (l s : ℤ) (v : Axis → ℤ) :
    (l * v a + s) • unit a + l • Function.update v a 0 = l • v + s • unit a := by
  funext i
  by_cases h : i = a
  · subst h
    simp [unit]
  · simp [unit,h]

theorem split_from (a : Axis) (l s : ℤ) (v X : Axis → ℤ) :
    X + (l * v a + s) • unit a + l • Function.update v a 0 = X + l • v + s • unit a := by
  rw [add_assoc,split_site,add_assoc]

theorem negate_update (e a : Axis) (v : Axis → ℤ) :
    negate e (Function.update v a 0) = Function.update (negate e v) a 0 := by
  funext i
  by_cases h : i = a
  · subst h
    simp [negate_apply]
  · simp [negate_apply,h]

omit [Extra] in
theorem mem_stretch {m j : ℕ} {s : ℤ} : s ∈ stretch m j ↔ -span m j ≤ s ∧ s ≤ span m j :=
  Finset.mem_Icc

omit [Extra] in
theorem zero_stretch (m j : ℕ) : (0:ℤ) ∈ stretch m j := by
  have := span_nonneg m j
  rw [mem_stretch]
  omega

/-! ## Gauge transformations and translations -/

section
variable (a : Axis) (m j : ℕ) (y : Cell → Uni N) (X Z b : Axis → ℤ) (c : Axis)
  (h : (Axis → ℤ) → Uni N)

theorem trail_regauge : trail a m j (regauge h y) X b =
    h X * trail a m j y X b * (h (X + wide m ^ j • b))⁻¹ := by
  rw [trail,shift_regauge,knits_regauge,way_regauge,smul_zero,zero_add,zero_add,add_comm X,trail]

theorem trail_shift : trail a m j (shift Z y) X b = trail a m j y (X + Z) b := by
  rw [trail,shift_shift,trail]

theorem trail_reflect (e : Axis) :
    trail a m j (reflectAlong e y) X b = trail a m j y (negate e X) (negate e b) := by
  rw [trail,WilsonFat.shift_reflect,knits_reflect,way_reflect,negate_zero,trail]

theorem slack_shift (s : ℤ) : slack a m j (shift Z y) X b s = slack a m j y (X + Z) b s := by
  rw [slack,poles_shift,poles_shift,trail_shift,trail_shift,add_right_comm X _ Z,
    add_right_comm X _ Z,slack]

theorem frame_regauge : frame a m j (regauge h y) X c =
    h X * frame a m j y X c * (h (X + wide m ^ j • unit c))⁻¹ := by
  unfold frame
  split_ifs with k
  · rw [poles_regauge,k]
  · rw [← mid_mul]
    refine congrArg _ (funext fun s => ?_)
    rw [poles_regauge,cord_regauge,poles_regauge,add_right_comm X (s • unit a)]
    group

theorem frame_shift : frame a m j (shift Z y) X c = frame a m j y (X + Z) c := by
  unfold frame
  split_ifs with k
  · rw [poles_shift]
  · refine congrArg _ (funext fun s => ?_)
    rw [poles_shift,cord_shift,poles_shift,add_right_comm X _ Z,add_right_comm X _ Z]

theorem spin_regauge : spin a m j (regauge h y) X = h X * spin a m j y X * (h X)⁻¹ := by
  induction j generalizing X with
  | zero => simp only [spin,mul_one,mul_inv_cancel]
  | succ j ih =>
    rw [spin,spin,← mid_mul]
    refine congrArg _ (funext fun i => ?_)
    rw [poles_regauge,trail_regauge,poles_regauge,ih,shift_regauge,knits_regauge,way_regauge,
      split_from,smul_zero,zero_add,zero_add,add_comm _ X]
    group

theorem spin_shift : spin a m j (shift Z y) X = spin a m j y (X + Z) := by
  induction j generalizing X with
  | zero => rfl
  | succ j ih =>
    rw [spin,spin]
    refine congrArg _ (funext fun i => ?_)
    rw [poles_shift,trail_shift,poles_shift,ih,shift_shift,add_right_comm X _ Z,
      add_right_comm X _ Z]

end

/-! ## Reflections -/

section
variable (a : Axis) (m j : ℕ) (y : Cell → Uni N) (X : Axis → ℤ) (c : Axis)

theorem spin_reflect (e : Axis) :
    spin a m j (reflectAlong e y) X = spin a m j y (negate e X) := by
  induction j generalizing X with
  | zero => rfl
  | succ j ih =>
    rw [spin,spin]
    by_cases k : e = a
    · subst k
      have E := mid_equiv (s := brick univ m ×ˢ stretch m j) (t := brick univ m ×ˢ stretch m j)
        (o := (0,0)) ((turnBox e).prodCongr (Equiv.neg ℤ)) (fun i => by
          rw [mem_product,mem_product,mem_stretch,mem_stretch]
          change _ ↔ negate e i.1 ∈ _ ∧ -span m j ≤ -i.2 ∧ -i.2 ≤ _
          rw [negate_brick]
          exact and_congr_right fun _ => ⟨fun h => by omega,fun h => by omega⟩)
        fun i => poles e m (j+1) y (negate e X) (wide m ^ j * i.1 e + i.2) *
          trail e m j y (negate e X + (wide m ^ j * i.1 e + i.2) • unit e)
            (Function.update i.1 e 0) *
          (poles e m j y (negate e X + wide m ^ j • i.1) i.2)⁻¹ *
          spin e m j y (negate e X + wide m ^ j • i.1) *
          (way (knits univ m j (shift (negate e X) y)) 0 i.1)⁻¹
      have o : (turnBox e).prodCongr (Equiv.neg ℤ) (0,0) = (0,0) :=
        Prod.ext (negate_zero e) neg_zero
      rw [o] at E
      rw [← E]
      refine congrArg _ (funext fun i => ?_)
      have e1 : ((turnBox e).prodCongr (Equiv.neg ℤ) i).1 = negate e i.1 := rfl
      have e2 : ((turnBox e).prodCongr (Equiv.neg ℤ) i).2 = -i.2 := rfl
      have e3 : wide m ^ j * negate e i.1 e + -i.2 = -(wide m ^ j * i.1 e + i.2) := by
        rw [negate_apply,ite_eq_left rfl]
        ring
      rw [e1,e2,e3,poles_reflect_same,trail_reflect,poles_reflect_same,ih,WilsonFat.shift_reflect,
        knits_reflect,way_reflect,negate_zero,negate_add,negate_smul,negate_unit_self,smul_neg,
        ← neg_smul,negate_add,negate_smul,negate_update]
    · have E := mid_equiv (s := brick univ m ×ˢ stretch m j) (t := brick univ m ×ˢ stretch m j)
        (o := (0,0)) ((turnBox e).prodCongr (Equiv.refl ℤ)) (fun i => by
          rw [mem_product,mem_product]
          change _ ↔ negate e i.1 ∈ _ ∧ i.2 ∈ _
          rw [negate_brick])
        fun i => poles a m (j+1) y (negate e X) (wide m ^ j * i.1 a + i.2) *
          trail a m j y (negate e X + (wide m ^ j * i.1 a + i.2) • unit a)
            (Function.update i.1 a 0) *
          (poles a m j y (negate e X + wide m ^ j • i.1) i.2)⁻¹ *
          spin a m j y (negate e X + wide m ^ j • i.1) *
          (way (knits univ m j (shift (negate e X) y)) 0 i.1)⁻¹
      have o : (turnBox e).prodCongr (Equiv.refl ℤ) (0,0) = (0,0) :=
        Prod.ext (negate_zero e) rfl
      rw [o] at E
      rw [← E]
      refine congrArg _ (funext fun i => ?_)
      have k' : a ≠ e := fun t => k t.symm
      have e1 : ((turnBox e).prodCongr (Equiv.refl ℤ) i).1 = negate e i.1 := rfl
      have e2 : ((turnBox e).prodCongr (Equiv.refl ℤ) i).2 = i.2 := rfl
      have e3 : negate e i.1 a = i.1 a := by rw [negate_apply,ite_eq_right k']
      rw [e1,e2,e3,poles_reflect_other _ _ _ _ k',trail_reflect,poles_reflect_other _ _ _ _ k',ih,
        WilsonFat.shift_reflect,knits_reflect,way_reflect,negate_zero,negate_add,negate_smul,
        negate_unit k',negate_add,negate_smul,negate_update]

theorem frame_reflect : frame a m j (reflectAlong c y) X c =
    (frame a m j y (negate c X - wide m ^ j • unit c) c)⁻¹ := by
  unfold frame
  split_ifs with k
  · subst k
    rw [poles_reflect_same,poles_neg]
  · rw [← mid_inv]
    refine congrArg _ (funext fun s => ?_)
    have k' : a ≠ c := fun t => k t.symm
    rw [poles_reflect_other _ _ _ _ k',cord_reflect_same,poles_reflect_other _ _ _ _ k',negate_add,
      negate_smul,negate_unit k',negate_add,negate_smul,negate_unit_self,smul_neg,← sub_eq_add_neg,
      sub_add_cancel,show negate c X + s • unit a - wide m ^ j • unit c =
        negate c X - wide m ^ j • unit c + s • unit a by abel]
    group

end

/-! ## Continuity -/

section
variable (a : Axis) (m j : ℕ) (X b : Axis → ℤ) (c : Axis)

theorem trail_cont : Continuous fun y : Cell → Uni N => trail a m j y X b :=
  (way_cont 0 b).comp ((knits_cont _ m j).comp (WilsonFat.shift_cont X))

theorem slack_cont (s : ℤ) : Continuous fun y : Cell → Uni N => slack a m j y X b s :=
  (((poles_cont a m (j+1) X s).inv.mul (trail_cont a m j X b)).mul (poles_cont a m j _ s)).mul
    (trail_cont a m j _ b).inv

theorem frame_cont : Continuous fun y : Cell → Uni N => frame a m j y X c := by
  unfold frame
  split_ifs
  · exact poles_cont a m j X _
  · exact mid_cont fun s => ((poles_cont a m j X s).mul (cord_cont (others a) c m j _)).mul
      (poles_cont a m j _ s).inv

theorem spin_cont : Continuous fun y : Cell → Uni N => spin a m j y X := by
  induction j generalizing X with
  | zero => exact continuous_const
  | succ j ih =>
    simp only [spin]
    exact mid_cont fun i => ((((poles_cont a m (j+1) X _).mul (trail_cont a m j _ _)).mul
      (poles_cont a m j _ _).inv).mul (ih _)).mul
        ((way_cont 0 i.1).comp ((knits_cont univ m j).comp (WilsonFat.shift_cont X))).inv

theorem twist_cont : Continuous fun y : Cell → Uni N => twist a m j c y X :=
  ((spin_cont a m j X).inv.mul (frame_cont a m j X c)).mul (spin_cont a m j _)

theorem hub_cont : Continuous fun y : Cell → Uni N => hub m j c y X := cord_cont univ c m j X

end

/-! ## Level zero -/

theorem _root_.Theory.WilsonTwist.twist_zero (a : Axis) (m : ℕ) (c : Axis) :
    twist (N := N) a m 0 c = hub m 0 c := by
  funext y X
  have e : frame a m 0 y X c = y (X,c) := by
    unfold frame
    split_ifs with k
    · rw [pow_zero,poles_one,pole_zero,k]
    · have s : stretch m 0 = {0} := by rw [stretch,span,neg_zero,Finset.Icc_self]
      rw [s]
      refine (mid_congr (v := fun _ => y (X,c)) (mem_singleton_self 0) fun i hi => ?_).trans
        (mid_const ⟨0,mem_singleton_self 0⟩ _)
      rw [mem_singleton.mp hi,poles_zero,poles_zero,inv_one,mul_one,one_mul,zero_smul,add_zero,
        cord_zero]
  rw [twist,spin,spin,inv_one,one_mul,mul_one,e,hub,cord_zero]

end
end Theory.WilsonTwistStep
