import math.WilsonTwistC

/-!
# The gauge in which all lines near a site are close to 1

The transports along the symmetric lines of level j from the site 0 give the gauge `comb`. The lines
of type a are seen in the gauge `base`, and at the height s over the sites of level j in the gauge
`lift s`. In these gauges the lines are the fields `hubs`, `frames` and `thins s`. This module
expresses the change of gauge and the lines of level j+1 by products and averages of these fields.
All statements are identities.
-/

set_option autoImplicit false

namespace Theory.WilsonTwistStep
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonFat Theory.WilsonComb
open Theory.WilsonSlack Theory.WilsonTwist
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

section
variable (a : Axis) (m j : ℕ) (y : Cell → Uni N)

/-- The transport along the symmetric lines from 0 to the site v of level j. -/
def comb (v : Axis → ℤ) : Uni N := way (knits univ m j y) 0 v

/-- The gauge of the lines of type a at the site v of level j. -/
def base (v : Axis → ℤ) : Uni N := comb m j y v * (spin a m j y (wide m ^ j • v))⁻¹

/-- This gauge at the height s over the site v. -/
def lift (s : ℤ) (v : Axis → ℤ) : Uni N := base a m j y v * poles a m j y (wide m ^ j • v) s

/-- The symmetric lines in their gauge. -/
def hubs : Cell → Uni N := regauge (comb m j y) (knits univ m j y)

/-- The lines of type a in their gauge. -/
def frames : Cell → Uni N :=
  regauge (base a m j y) fun e => frame a m j y (wide m ^ j • e.1) e.2

/-- The lines in the slice at the height s in their gauge. -/
def thins (s : ℤ) : Cell → Uni N :=
  regauge (lift a m j y s) (knits (others a) m j (shift (s • unit a) y))

/-- The path from the site v of level j to the site v + i₁ at the height i₂, which goes first along
the axis and then in a slice. -/
def path (v : Axis → ℤ) (i : (Axis → ℤ) × ℤ) : Uni N :=
  base a m j y v * poles a m (j+1) y (wide m ^ j • v) (wide m ^ j * i.1 a + i.2) *
    trail a m j y (wide m ^ j • v + (wide m ^ j * i.1 a + i.2) • unit a) (Function.update i.1 a 0) *
      (lift a m j y i.2 (v + i.1))⁻¹

/-- The defect of the path over a whole block along the axis. -/
def gap (i : (Axis → ℤ) × ℤ) : Uni N :=
  (way (thins a m j y i.2) (wide m • unit a + i.1 a • unit a) (Function.update i.1 a 0))⁻¹ *
    (lift a m j y i.2 (wide m • unit a + i.1 a • unit a) *
      (slack a m j y ((wide m ^ j * i.1 a + i.2) • unit a) (Function.update i.1 a 0)
        (wide m ^ (j+1)))⁻¹ * (lift a m j y i.2 (wide m • unit a + i.1 a • unit a))⁻¹) *
    way (thins a m j y i.2) (wide m • unit a + i.1 a • unit a) (Function.update i.1 a 0)

variable (v b : Axis → ℤ) (c : Axis) (s t : ℤ)

omit [Fintype N] [DecidableEq N] in
theorem update_add (b : Axis → ℤ) : b a • unit a + Function.update b a 0 = b := by
  funext i
  by_cases h : i = a
  · subst h
    simp [unit]
  · simp [unit,h]

theorem comb_zero : comb m j y 0 = 1 := way_zero _ _

theorem frames_twist : frames a m j y (v,c) =
    comb m j y v * twist a m j c y (wide m ^ j • v) * (comb m j y (v + unit c))⁻¹ := by
  change base a m j y v * frame a m j y (wide m ^ j • v) c * (base a m j y (v + unit c))⁻¹ = _
  rw [base,base,twist,← smul_add]
  group

theorem hubs_hub : hubs m j y (v,c) =
    comb m j y v * hub m j c y (wide m ^ j • v) * (comb m j y (v + unit c))⁻¹ := by
  have e := knits_cord univ m j y 0 c v
  rw [shift_zero,zero_add] at e
  change comb m j y v * knits univ m j y (v,c) * (comb m j y (v + unit c))⁻¹ = _
  rw [e]
  rfl

theorem way_hubs : way (hubs m j y) v b =
    comb m j y v * way (knits univ m j y) v b * (comb m j y (v + b))⁻¹ := way_regauge _ _ _ _

theorem way_hubs_zero : way (hubs m j y) 0 b = 1 := by
  rw [way_hubs,comb_zero,one_mul,zero_add]
  exact mul_inv_cancel _

/-- A path of lines in a slice, seen from a slice at a small height. -/
theorem trail_slice : trail a m j y (wide m ^ j • v + s • unit a) b =
    way (knits (others a) m j (shift (s • unit a) y)) v b := by
  rw [trail,← shift_shift,knits_shift,way_shift,zero_add]

theorem way_thins : way (thins a m j y s) v b = lift a m j y s v *
    trail a m j y (wide m ^ j • v + s • unit a) b * (lift a m j y s (v + b))⁻¹ := by
  rw [trail_slice]
  exact way_regauge _ _ _ _

theorem leg_poles : leg (fun e : Cell => frame a m j y (wide m ^ j • e.1) e.2) v a t =
    poles a m j y (wide m ^ j • v) (wide m ^ j * t) := by
  refine two_sided (p := fun t => leg (fun e : Cell => frame a m j y (wide m ^ j • e.1) e.2) v a t =
    poles a m j y (wide m ^ j • v) (wide m ^ j * t)) (by rw [mul_zero]; rfl) (fun t => ?_) t
  have e : frame a m j y (wide m ^ j • (v + t • unit a)) a =
      poles a m j y (wide m ^ j • v + (wide m ^ j * t) • unit a) (wide m ^ j) := by
    rw [frame,ite_eq_left rfl,smul_add,smul_smul]
  rw [leg_succ,mul_add,mul_one,poles_add]
  change _ ↔ _ * frame a m j y (wide m ^ j • (v + t • unit a)) a = _
  rw [e,mul_left_inj]

theorem leg_frames : leg (frames a m j y) v a t = base a m j y v *
    poles a m j y (wide m ^ j • v) (wide m ^ j * t) * (base a m j y (v + t • unit a))⁻¹ := by
  rw [← leg_poles]
  exact leg_regauge _ _ _ _ _

/-! ## The paths and the change of gauge -/

/-- The path as a product of lines close to 1. -/
theorem path_split (i : (Axis → ℤ) × ℤ) : path a m j y v i =
    leg (frames a m j y) v a (i.1 a) * (lift a m j y i.2 (v + i.1 a • unit a) *
      (slack a m j y (wide m ^ j • v) 0 (wide m ^ j * i.1 a + i.2))⁻¹ *
        (lift a m j y i.2 (v + i.1 a • unit a))⁻¹) *
      way (thins a m j y i.2) (v + i.1 a • unit a) (Function.update i.1 a 0) := by
  have e1 : wide m ^ j • (v + i.1 a • unit a) = wide m ^ j • v + (wide m ^ j * i.1 a) • unit a := by
    rw [smul_add,smul_smul]
  have e2 : v + i.1 a • unit a + Function.update i.1 a 0 = v + i.1 := by
    rw [add_assoc,update_add]
  have e3 : slack a m j y (wide m ^ j • v) 0 (wide m ^ j * i.1 a + i.2) =
      (poles a m (j+1) y (wide m ^ j • v) (wide m ^ j * i.1 a + i.2))⁻¹ *
        (poles a m j y (wide m ^ j • v) (wide m ^ j * i.1 a) *
          poles a m j y (wide m ^ j • v + (wide m ^ j * i.1 a) • unit a) i.2) := by
    rw [slack,trail,trail,way_zero,way_zero,mul_one,inv_one,mul_one,smul_zero,add_zero,
      poles_add a m j]
  rw [way_thins,leg_frames,e2,e3,path,lift,lift,e1,add_assoc (wide m ^ j • v),← add_smul]
  group

theorem spin_path : base a m j y v * spin a m (j+1) y (wide m ^ j • v) * (comb m j y v)⁻¹ =
    mid (brick univ m ×ˢ stretch m j) (0,0) fun i =>
      path a m j y v i * (way (hubs m j y) v i.1)⁻¹ := by
  rw [spin,← mid_mul]
  refine congrArg _ (funext fun i => ?_)
  rw [knits_shift,way_shift,zero_add,way_hubs,path,lift,base,base,← smul_add]
  group

theorem hub_path : hub m (j+1) c y 0 * (comb m j y (wide m • unit c))⁻¹ =
    mid (brick univ m) 0 fun b => leg (hubs m j y) b c (wide m) *
      (way (hubs m j y) (wide m • unit c) b)⁻¹ := by
  rw [hub,cord_succ,shift_zero,← mid_right]
  refine congrArg _ (funext fun b => ?_)
  have e : leg (hubs m j y) b c (wide m) = comb m j y b * leg (knits univ m j y) b c (wide m) *
      (comb m j y (b + wide m • unit c))⁻¹ := leg_regauge _ _ _ _ _
  rw [e,way_hubs]
  simp only [strand,smul_zero,zero_add]
  rw [add_comm b]
  simp only [comb]
  group

theorem twist_parts : twist a m (j+1) c y 0 * (comb m j y (wide m • unit c))⁻¹ =
    (base a m j y 0 * spin a m (j+1) y 0)⁻¹ *
      (base a m j y 0 * frame a m (j+1) y 0 c * (base a m j y (wide m • unit c))⁻¹) *
      (base a m j y (wide m • unit c) * spin a m (j+1) y (wide m ^ j • wide m • unit c) *
        (comb m j y (wide m • unit c))⁻¹) := by
  rw [twist,zero_add,pow_succ,mul_smul]
  group

theorem spin_first : base a m j y 0 * spin a m (j+1) y 0 =
    mid (brick univ m ×ˢ stretch m j) (0,0) (path a m j y 0) := by
  have e := spin_path a m j y 0
  simp only [way_hubs_zero,inv_one,mul_one,comb_zero,smul_zero] at e
  exact e

/-! ## The lines of level j+1 in a direction different from a -/

/-- One member of the average for a line of level j+1. -/
def member (i : (Axis → ℤ) × ℤ) : Uni N := path a m j y 0 i *
  leg (thins a m j y i.2) i.1 c (wide m) * (path a m j y (wide m • unit c) i)⁻¹

theorem member_eq (i : (Axis → ℤ) × ℤ) : base a m j y 0 *
    (poles a m (j+1) y 0 (wide m ^ j * i.1 a + i.2) *
      strand m (knits (others a) m j (shift ((wide m ^ j * i.1 a + i.2) • unit a) y)) (0,c)
        (Function.update i.1 a 0) *
      (poles a m (j+1) y (wide m ^ (j+1) • unit c) (wide m ^ j * i.1 a + i.2))⁻¹) *
    (base a m j y (wide m • unit c))⁻¹ = member a m j y c i := by
  have e1 := trail_slice a m j y 0 (Function.update i.1 a 0) (wide m ^ j * i.1 a + i.2)
  have e2 := trail_slice a m j y (wide m • unit c) (Function.update i.1 a 0)
    (wide m ^ j * i.1 a + i.2)
  have e3 : knits (others a) m j (shift ((wide m ^ j * i.1 a + i.2) • unit a) y) =
      shift (i.1 a • unit a) (knits (others a) m j (shift (i.2 • unit a) y)) := by
    rw [← knits_shift,shift_shift,smul_smul,← add_smul]
  have e4 : leg (knits (others a) m j (shift ((wide m ^ j * i.1 a + i.2) • unit a) y))
      (Function.update i.1 a 0) c (wide m) =
      leg (knits (others a) m j (shift (i.2 • unit a) y)) i.1 c (wide m) := by
    rw [e3,leg_shift,add_comm,update_add]
  have e5 : leg (thins a m j y i.2) i.1 c (wide m) = lift a m j y i.2 i.1 *
      leg (knits (others a) m j (shift (i.2 • unit a) y)) i.1 c (wide m) *
        (lift a m j y i.2 (i.1 + wide m • unit c))⁻¹ := leg_regauge _ _ _ _ _
  have e6 : (wide m ^ (j+1) • unit c : Axis → ℤ) = wide m ^ j • wide m • unit c := by
    rw [smul_smul,pow_succ]
  rw [member,path,path,e1,e2,e5,e6]
  simp only [strand,smul_zero,zero_add]
  rw [e4,add_comm i.1]
  group

/-- The number of whole blocks in the step s along the axis. -/
def turns (m j : ℕ) (s : ℤ) : ℤ := (s + span m j) / wide m ^ j

/-- The rest of the step s along the axis. -/
def rest (m j : ℕ) (s : ℤ) : ℤ := (s + span m j) % wide m ^ j - span m j

omit [Extra] in
theorem turns_rest (s : ℤ) : wide m ^ j * turns m j s + rest m j s = s := by
  have e := Int.mul_ediv_add_emod (s + span m j) (wide m ^ j)
  unfold turns rest
  linarith only [e]

/-- The site of level j and the height which belong to a step along the axis and to a site b. -/
def glue (s : ℤ) (b : Axis → ℤ) : (Axis → ℤ) × ℤ := (turns m j s • unit a + b,rest m j s)

theorem glue_axis (hb : b a = 0) : (glue a m j s b).1 a = turns m j s := by
  simp [glue,unit,hb]

theorem glue_step (hb : b a = 0) :
    wide m ^ j * (glue a m j s b).1 a + (glue a m j s b).2 = s := by
  rw [glue_axis a m j b s hb]
  exact turns_rest m j s

theorem glue_slice (hb : b a = 0) : Function.update (glue a m j s b).1 a 0 = b := by
  funext i
  by_cases h : i = a
  · subst h
    simp [hb]
  · simp [glue,unit,h]

theorem frame_other (h : c ≠ a) :
    base a m j y 0 * frame a m (j+1) y 0 c * (base a m j y (wide m • unit c))⁻¹ =
      mid (stretch m (j+1)) 0 fun s => mid (brick (others a) m) 0 fun b =>
        member a m j y c (glue a m j s b) := by
  rw [frame,ite_eq_right h,← mid_mul]
  refine congrArg _ (funext fun s => ?_)
  rw [zero_add,zero_add,cord_succ,← mid_mul,← mid_mul]
  refine mid_congr zero_brick fun b hb => ?_
  have hb' : b a = 0 := by
    have k := mem_brick.mp hb a
    rwa [ite_eq_right (by simp [mem_others])] at k
  have e := member_eq a m j y c (glue a m j s b)
  rw [glue_step a m j b s hb',glue_slice a m j b s hb'] at e
  exact e

/-! ## The line of level j+1 in the direction a -/

theorem poles_swap (X : Axis → ℤ) (s t : ℤ) :
    poles a m j y X s * poles a m j y (X + s • unit a) t =
      poles a m j y X t * poles a m j y (X + t • unit a) s := by
  rw [← poles_add,← poles_add,add_comm]

theorem frame_along (i : (Axis → ℤ) × ℤ) :
    base a m j y 0 * frame a m (j+1) y 0 a * (base a m j y (wide m • unit a))⁻¹ *
        path a m j y (wide m • unit a) i =
      path a m j y 0 i * leg (frames a m j y) i.1 a (wide m) * gap a m j y i := by
  have L : wide m ^ (j+1) = wide m ^ j * wide m := pow_succ _ _
  have x1 : (wide m ^ j • wide m • unit a : Axis → ℤ) = wide m ^ (j+1) • unit a := by
    rw [smul_smul,L]
  have x2 : wide m ^ j • (wide m • unit a + i.1 a • unit a) + i.2 • unit a =
      (wide m ^ j * i.1 a + i.2) • unit a + wide m ^ (j+1) • (unit a : Axis → ℤ) := by
    rw [L]
    module
  have x3 : wide m • unit a + i.1 a • unit a + Function.update i.1 a 0 = wide m • unit a + i.1 := by
    rw [add_assoc,update_add]
  have x4 := split_site a (wide m ^ j) i.2 i.1
  have x5 : wide m ^ j • (wide m • unit a + i.1) = wide m ^ j • i.1 + wide m ^ (j+1) • unit a := by
    rw [smul_add,x1,add_comm]
  have h1 := poles_swap a m (j+1) y 0 (wide m ^ (j+1)) (wide m ^ j * i.1 a + i.2)
  have h2 := poles_swap a m j y (wide m ^ j • i.1) (wide m ^ (j+1)) i.2
  rw [zero_add,zero_add] at h1
  rw [gap,way_thins,path,path,leg_frames,slack,frame,ite_eq_left rfl,x2,x3,x4,lift,lift,lift,x5,x1,
    smul_zero,zero_add,zero_add,← L,add_comm i.1 (wide m • unit a)]
  rw [← eq_mul_inv_iff_mul_eq] at h1 h2
  rw [h1,h2]
  group

end

end
end Theory.WilsonTwistStep
