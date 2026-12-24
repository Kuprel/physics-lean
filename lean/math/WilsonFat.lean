import math.WilsonFollow

/-!
# Fat lines and fat poles

`cord A m j y X c` is the line of level j from X to X + B^j e_c. It averages over the directions in
A. For an axis a, `pole a m j y X` is the averaged transport from X to X + e_a, which connects the
lines of the two slices, and `poles a m j y X s` is the product of the poles over s steps. This
module collects their behaviour under gauge transformations, translations and reflections, their
continuity, and the links on which they depend.
-/

set_option autoImplicit false

namespace Theory.WilsonFat
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonComb
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

/-- The axes different from a. -/
def others (a : Axis) : Finset Axis := univ.erase a

theorem mem_others {a c : Axis} : c ∈ others a ↔ c ≠ a := by simp [others]

/-- The line of level j from X in the direction c. -/
def cord (A : Finset Axis) (m j : ℕ) (y : Cell → Uni N) (X : Axis → ℤ) (c : Axis) : Uni N :=
  knits A m j (shift X y) (0,c)

/-- The averaged transport from X to X + e_a. -/
def pole (a : Axis) (m j : ℕ) (y : Cell → Uni N) (X : Axis → ℤ) : Uni N :=
  ties (others a) m (shift X y) (shift (X + unit a) y) (fun v => y (v + X,a)) j 0

/-- The product of the poles over s steps along the axis a. -/
def poles (a : Axis) (m j : ℕ) (y : Cell → Uni N) (X : Axis → ℤ) (s : ℤ) : Uni N :=
  leg (fun e => pole a m j y e.1) X a s

theorem shift_shift {G : Type} (a b : Axis → ℤ) (y : Cell → G) :
    shift a (shift b y) = shift (a + b) y := by
  funext e
  simp only [shift,add_assoc]

theorem shift_zero {G : Type} (y : Cell → G) : shift 0 y = y := by
  funext e
  simp only [shift,add_zero]

theorem shift_reflect {G : Type} [Group G] (b : Axis) (X : Axis → ℤ) (y : Cell → G) :
    shift X (reflectAlong b y) = reflectAlong b (shift (negate b X) y) := by
  funext ⟨v,c⟩
  by_cases h : c = b
  · subst h
    change reflectAlong c y (v + X,c) = _
    rw [reflect_same,reflect_same]
    change _ = (y (negate c (v + unit c) + negate c X,c))⁻¹
    rw [← negate_add,add_right_comm]
  · change reflectAlong b y (v + X,c) = _
    rw [reflect_other _ h,reflect_other _ h,negate_add]
    rfl

section
variable (A : Finset Axis) (a : Axis) (m j : ℕ) (y : Cell → Uni N) (X Z : Axis → ℤ) (c : Axis)
  (h : (Axis → ℤ) → Uni N)

/-! ## Lines -/

theorem cord_zero : cord A m 0 y X c = y (X,c) := by
  change y (0 + X,c) = _
  rw [zero_add]

/-- The lines of level j form a field on the lattice with the origin X. -/
theorem knits_cord (v : Axis → ℤ) :
    knits A m j (shift X y) (v,c) = cord A m j y (X + wide m ^ j • v) c := by
  have e : shift (X + wide m ^ j • v) y = shift (wide m ^ j • v) (shift X y) := by
    rw [shift_shift,add_comm]
  rw [cord,e,knits_shift]
  change _ = knits A m j (shift X y) (0 + v,c)
  rw [zero_add]

theorem cord_succ : cord A m (j+1) y X c =
    mid (brick A m) 0 (strand m (knits A m j (shift X y)) (0,c)) := rfl

theorem cord_regauge : cord A m j (regauge h y) X c =
    h X * cord A m j y X c * (h (X + wide m ^ j • unit c))⁻¹ := by
  rw [cord,shift_regauge,knits_regauge,regauge_apply]
  change h (wide m ^ j • (0 : Axis → ℤ) + X) * _ *
    (h (wide m ^ j • ((0 : Axis → ℤ) + unit c) + X))⁻¹ = _
  rw [smul_zero,zero_add,zero_add,add_comm _ X]
  rfl

theorem cord_shift : cord A m j (shift Z y) X c = cord A m j y (X + Z) c := by
  rw [cord,shift_shift,cord]

variable {c} in
theorem cord_reflect_other {b : Axis} (k : c ≠ b) :
    cord A m j (reflectAlong b y) X c = cord A m j y (negate b X) c := by
  rw [cord,shift_reflect,knits_reflect,reflect_other _ k,negate_zero]
  rfl

theorem cord_reflect_same (b : Axis) : cord A m j (reflectAlong b y) X b =
    (cord A m j y (negate b X - wide m ^ j • unit b) b)⁻¹ := by
  rw [cord,shift_reflect,knits_reflect,reflect_same,zero_add,negate_unit_self,knits_cord,smul_neg,
    ← sub_eq_add_neg]

/-! ## Poles -/

theorem pole_zero : pole a m 0 y X = y (X,a) := by
  change y (0 + X,a) = _
  rw [zero_add]

theorem ties_pole (v : Axis → ℤ) :
    ties (others a) m (shift X y) (shift (X + unit a) y) (fun v => y (v + X,a)) j v =
      pole a m j y (X + wide m ^ j • v) := by
  have t := ties_shift (others a) m (shift X y) (shift (X + unit a) y) (fun v => y (v + X,a)) v j 0
  rw [zero_add] at t
  rw [← t,pole,shift_shift,shift_shift,show wide m ^ j • v + X = X + wide m ^ j • v by abel,
    show wide m ^ j • v + (X + unit a) = X + wide m ^ j • v + unit a by abel]
  congr 1
  funext w
  rw [add_assoc,add_comm X]

theorem pole_succ : pole a m (j+1) y X = mid (brick (others a) m) 0
    (rung m (knits (others a) m j (shift X y)) (knits (others a) m j (shift (X + unit a) y))
      (fun v => pole a m j y (X + wide m ^ j • v)) 0) := by
  rw [pole,ties,tie,show ties (others a) m (shift X y) (shift (X + unit a) y)
    (fun v => y (v + X,a)) j = fun v => pole a m j y (X + wide m ^ j • v) from
      funext fun v => ties_pole a m j y X v]

theorem pole_regauge :
    pole a m j (regauge h y) X = h X * pole a m j y X * (h (X + unit a))⁻¹ := by
  have t := ties_regauge (others a) m (shift X y) (shift (X + unit a) y) (fun v => y (v + X,a))
    (fun v => h (v + X)) (fun v => h (v + (X + unit a))) j 0
  rw [pole,shift_regauge,shift_regauge,pole]
  simp only [smul_zero,zero_add] at t
  rw [← t]
  congr 1
  funext v
  rw [regauge_apply,add_assoc]

theorem pole_shift : pole a m j (shift Z y) X = pole a m j y (X + Z) := by
  rw [pole,shift_shift,shift_shift,pole,add_right_comm X (unit a) Z]
  congr 1
  funext v
  change y (v + X + Z,a) = _
  rw [add_assoc]

variable {a} in
theorem pole_reflect_other {b : Axis} (k : a ≠ b) :
    pole a m j (reflectAlong b y) X = pole a m j y (negate b X) := by
  have t := ties_reflect (others a) m (shift (negate b X) y) (shift (negate b X + unit a) y)
    (fun v => y (v + negate b X,a)) b j 0
  rw [negate_zero] at t
  rw [pole,shift_reflect,shift_reflect,negate_add,negate_unit k,pole,← t]
  congr 1
  funext v
  rw [reflect_other _ k,negate_add]

theorem pole_reflect_same :
    pole a m j (reflectAlong a y) X = (pole a m j y (negate a X - unit a))⁻¹ := by
  have t := ties_reflect (others a) m (shift (negate a X) y) (shift (negate a X - unit a) y)
    (fun v => (y (v + (negate a X - unit a),a))⁻¹) a j 0
  have s := ties_inv (others a) m (shift (negate a X - unit a) y) (shift (negate a X) y)
    (fun v => y (v + (negate a X - unit a),a)) j 0
  rw [negate_zero] at t
  rw [pole,shift_reflect,shift_reflect,negate_add,negate_unit_self,← sub_eq_add_neg,pole,
    sub_add_cancel,← s,← t]
  congr 1
  funext v
  rw [reflect_same,negate_add,negate_add,negate_unit_self,add_assoc,← sub_eq_add_neg]

/-! ## Products of poles -/

theorem poles_zero : poles a m j y X 0 = 1 := rfl

theorem poles_one : poles a m j y X 1 = pole a m j y X := leg_one _ _ _

theorem poles_succ (s : ℤ) :
    poles a m j y X (s+1) = poles a m j y X s * pole a m j y (X + s • unit a) := leg_succ _ _ _ _

theorem poles_add (s t : ℤ) :
    poles a m j y X (s+t) = poles a m j y X s * poles a m j y (X + s • unit a) t := leg_add _ _ _ _ _

theorem poles_neg (s : ℤ) : poles a m j y X (-s) = (poles a m j y (X - s • unit a) s)⁻¹ :=
  leg_neg _ _ _ _

theorem leg_congr {H : Type} [Group H] {x x' : Cell → H} {v : Axis → ℤ} {c : Axis}
    (h : ∀ t : ℤ, x (v + t • unit c,c) = x' (v + t • unit c,c)) (n : ℤ) :
    leg x v c n = leg x' v c n := congrArg (fun f => walk f n) (funext h)

theorem poles_level (s : ℤ) : poles a m 0 y X s = leg y X a s :=
  leg_congr (fun _ => pole_zero _ _ _ _) s

theorem poles_regauge (s : ℤ) : poles a m j (regauge h y) X s =
    h X * poles a m j y X s * (h (X + s • unit a))⁻¹ := by
  rw [poles,poles,← leg_regauge]
  exact leg_congr (fun t => pole_regauge _ _ _ _ _ _) s

theorem poles_shift (s : ℤ) : poles a m j (shift Z y) X s = poles a m j y (X + Z) s :=
  congrArg (fun f => walk f s) (funext fun t => by
    change pole a m j (shift Z y) (X + t • unit a) = pole a m j y (X + Z + t • unit a)
    rw [pole_shift,add_right_comm])

variable {a} in
theorem poles_reflect_other {b : Axis} (k : a ≠ b) (s : ℤ) :
    poles a m j (reflectAlong b y) X s = poles a m j y (negate b X) s :=
  congrArg (fun f => walk f s) (funext fun t => by
    change pole a m j (reflectAlong b y) (X + t • unit a) = pole a m j y (negate b X + t • unit a)
    rw [pole_reflect_other _ _ _ _ k,negate_add,negate_smul,negate_unit k])

theorem poles_reflect_same (s : ℤ) :
    poles a m j (reflectAlong a y) X s = poles a m j y (negate a X) (-s) := by
  rw [poles,poles,← negate_negate a X,← leg_reflect_same,negate_negate]
  refine leg_congr (fun t => ?_) s
  change pole a m j (reflectAlong a y) (X + t • unit a) = _
  rw [pole_reflect_same,reflect_same,negate_add a (X + t • unit a),negate_unit_self,← sub_eq_add_neg]

end

end
end Theory.WilsonFat
