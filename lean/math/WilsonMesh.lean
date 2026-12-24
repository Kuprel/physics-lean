import math.WilsonKnit

/-!
# Block averages of lines

Let x be a field of unitary matrices on the links. The lattice is divided into blocks of side
B = 2m+1. `knit A m x` is a new field. Its value at the link from y to y + e_c is the unitary
average of the transports from By to B(y + e_c) which first go to By + b, then run B links in the
direction c, and then go back by the displacement -b. Here b runs over the brick |b_i| ≤ m for the
axes i in A. `tie A m x k x'` averages maps k between two fields x and x' in the same way.

These operations commute with gauge transformations, translations and all reflections of the axes.
-/

set_option autoImplicit false

namespace Theory.WilsonMesh
open Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit
noncomputable section

section
variable [Extra] {A : Finset Axis} {m : ℕ} {b : Axis → ℤ}

/-- The brick of the sites b with |b_c| ≤ m for c in A, and b_c = 0 for the other axes. -/
def brick (A : Finset Axis) (m : ℕ) : Finset (Axis → ℤ) :=
  Fintype.piFinset fun c => if c ∈ A then Finset.Icc (-(m:ℤ)) m else {0}

theorem mem_brick : b ∈ brick A m ↔ ∀ c, if c ∈ A then -(m:ℤ) ≤ b c ∧ b c ≤ m else b c = 0 := by
  rw [brick,Fintype.mem_piFinset]
  refine forall_congr' fun c => ?_
  split_ifs <;> simp

theorem zero_brick : (0 : Axis → ℤ) ∈ brick A m := mem_brick.mpr fun c => by
  split_ifs <;> simp

theorem negate_brick (a : Axis) : negate a b ∈ brick A m ↔ b ∈ brick A m := by
  rw [mem_brick,mem_brick]
  refine forall_congr' fun c => ?_
  rw [negate_apply]
  split_ifs <;> constructor <;> intro h <;> omega

/-- The side of a block. -/
def wide (m : ℕ) : ℤ := 2*m+1

end

section
variable [Extra] {H : Type} [Group H] (m : ℕ) (x x' : Cell → H) (k : (Axis → ℤ) → H)

/-- One member of the average for a link. -/
def strand (e : Cell) (b : Axis → ℤ) : H :=
  way x (wide m • e.1) b * leg x (wide m • e.1 + b) e.2 (wide m) *
    (way x (wide m • (e.1 + unit e.2)) b)⁻¹

/-- One member of the average for a site. -/
def rung (y b : Axis → ℤ) : H :=
  way x (wide m • y) b * k (wide m • y + b) * (way x' (wide m • y) b)⁻¹

theorem strand_regauge (h : (Axis → ℤ) → H) (e : Cell) (b : Axis → ℤ) :
    strand m (regauge h x) e b =
      h (wide m • e.1) * strand m x e b * (h (wide m • (e.1 + unit e.2)))⁻¹ := by
  have t : wide m • e.1 + b + wide m • unit e.2 = wide m • (e.1 + unit e.2) + b := by
    rw [smul_add,add_right_comm]
  simp only [strand,way_regauge,leg_regauge,t]
  group

theorem rung_regauge (h h' : (Axis → ℤ) → H) (y b : Axis → ℤ) :
    rung m (regauge h x) (regauge h' x') (fun v => h v * k v * (h' v)⁻¹) y b =
      h (wide m • y) * rung m x x' k y b * (h' (wide m • y))⁻¹ := by
  simp only [rung,way_regauge]
  group

theorem strand_shift (w : Axis → ℤ) (e : Cell) (b : Axis → ℤ) :
    strand m (shift (wide m • w) x) e b = strand m x (e.1 + w,e.2) b := by
  simp only [strand,way_shift,leg_shift]
  rw [show wide m • e.1 + b + wide m • w = wide m • (e.1 + w) + b by module,
    show wide m • (e.1 + unit e.2) + wide m • w = wide m • (e.1 + w + unit e.2) by module,
    ← smul_add]

theorem rung_shift (w y b : Axis → ℤ) :
    rung m (shift (wide m • w) x) (shift (wide m • w) x') (fun v => k (v + wide m • w)) y b =
      rung m x x' k (y + w) b := by
  simp only [rung,way_shift]
  rw [show wide m • y + b + wide m • w = wide m • (y + w) + b by module,← smul_add]

theorem rung_inv (y b : Axis → ℤ) :
    rung m x' x (fun v => (k v)⁻¹) y b = (rung m x x' k y b)⁻¹ := by
  simp only [rung]
  group

theorem strand_reflect_other {a c : Axis} (h : c ≠ a) (v b : Axis → ℤ) :
    strand m (reflectAlong a x) (v,c) b = strand m x (negate a v,c) (negate a b) := by
  simp only [strand,way_reflect,leg_reflect_other x h,negate_add,negate_smul,negate_unit h]

theorem strand_reflect_same (a : Axis) (v b : Axis → ℤ) :
    strand m (reflectAlong a x) (v,a) b = (strand m x (negate a (v + unit a),a) (negate a b))⁻¹ := by
  simp only [strand,way_reflect,leg_reflect_same,negate_add,negate_smul,negate_unit_self,leg_neg]
  rw [show negate a v + -unit a + unit a = negate a v by abel,
    show wide m • negate a v + negate a b - wide m • unit a =
      wide m • (negate a v + -unit a) + negate a b by module]
  group

theorem rung_reflect (a : Axis) (y b : Axis → ℤ) :
    rung m (reflectAlong a x) (reflectAlong a x') (fun v => k (negate a v)) y b =
      rung m x x' k (negate a y) (negate a b) := by
  simp only [rung,way_reflect,negate_add,negate_smul]

end

section
variable [Extra] {N : Type} [Fintype N] [DecidableEq N] (A : Finset Axis) (m : ℕ)
  (x x' : Cell → Uni N) (k : (Axis → ℤ) → Uni N)

/-- The field of block averages. -/
def knit (x : Cell → Uni N) : Cell → Uni N := fun e => mid (brick A m) 0 (strand m x e)

/-- The block averages of the maps k between the fields x and x'. -/
def tie : (Axis → ℤ) → Uni N := fun y => mid (brick A m) 0 (rung m x x' k y)

theorem knit_regauge (h : (Axis → ℤ) → Uni N) :
    knit A m (regauge h x) = regauge (fun y => h (wide m • y)) (knit A m x) := by
  funext e
  rw [regauge_apply,knit,knit,← mid_mul]
  exact congrArg _ (funext fun b => strand_regauge m x h e b)

theorem tie_regauge (h h' : (Axis → ℤ) → Uni N) (y : Axis → ℤ) :
    tie A m (regauge h x) (regauge h' x') (fun v => h v * k v * (h' v)⁻¹) y =
      h (wide m • y) * tie A m x x' k y * (h' (wide m • y))⁻¹ := by
  rw [tie,tie,← mid_mul]
  exact congrArg _ (funext fun b => rung_regauge m x x' k h h' y b)

theorem knit_shift (w : Axis → ℤ) :
    knit A m (shift (wide m • w) x) = shift w (knit A m x) := by
  funext e
  change mid (brick A m) 0 (strand m (shift (wide m • w) x) e) =
    mid (brick A m) 0 (strand m x (e.1 + w,e.2))
  rw [show strand m (shift (wide m • w) x) e = strand m x (e.1 + w,e.2) from
    funext fun b => strand_shift m x w e b]

theorem tie_shift (w y : Axis → ℤ) :
    tie A m (shift (wide m • w) x) (shift (wide m • w) x') (fun v => k (v + wide m • w)) y =
      tie A m x x' k (y + w) := by
  rw [tie,tie,show rung m (shift (wide m • w) x) (shift (wide m • w) x')
    (fun v => k (v + wide m • w)) y = rung m x x' k (y + w) from
      funext fun b => rung_shift m x x' k w y b]

/-- The reflection of the sites of a brick. -/
def turnBox (a : Axis) : (Axis → ℤ) ≃ (Axis → ℤ) :=
  ⟨negate a,negate a,negate_negate a,negate_negate a⟩

theorem mid_turn (a : Axis) (v : (Axis → ℤ) → Uni N) :
    mid (brick A m) 0 (fun b => v (negate a b)) = mid (brick A m) 0 v := by
  have h := mid_equiv (s := brick A m) (t := brick A m) (o := 0) (turnBox a)
    (fun b => (negate_brick a).symm) v
  have z : turnBox a 0 = 0 := negate_zero a
  rwa [z] at h

theorem knit_reflect (a : Axis) : knit A m (reflectAlong a x) = reflectAlong a (knit A m x) := by
  funext ⟨v,c⟩
  by_cases h : c = a
  · subst h
    rw [reflect_same,knit,knit,← mid_inv,show strand m (reflectAlong c x) (v,c) =
      fun b => (strand m x (negate c (v + unit c),c) (negate c b))⁻¹ from
        funext fun b => strand_reflect_same m x c v b]
    exact mid_turn A m c fun b => (strand m x (negate c (v + unit c),c) b)⁻¹
  · rw [reflect_other _ h,knit,knit,show strand m (reflectAlong a x) (v,c) =
      fun b => strand m x (negate a v,c) (negate a b) from
        funext fun b => strand_reflect_other m x h v b]
    exact mid_turn A m a _

theorem tie_reflect (a : Axis) (y : Axis → ℤ) :
    tie A m (reflectAlong a x) (reflectAlong a x') (fun v => k (negate a v)) y =
      tie A m x x' k (negate a y) := by
  rw [tie,tie,show rung m (reflectAlong a x) (reflectAlong a x') (fun v => k (negate a v)) y =
    fun b => rung m x x' k (negate a y) (negate a b) from
      funext fun b => rung_reflect m x x' k a y b]
  exact mid_turn A m a _

theorem tie_inv (y : Axis → ℤ) : tie A m x' x (fun v => (k v)⁻¹) y = (tie A m x x' k y)⁻¹ := by
  rw [tie,tie,← mid_inv]
  exact congrArg _ (funext fun b => rung_inv m x x' k y b)

theorem tie_self (y : Axis → ℤ) : tie A m x x (fun _ => 1) y = 1 := by
  have e : rung m x x (fun _ => (1 : Uni N)) y = fun _ => 1 := funext fun b => by
    rw [rung,mul_one,mul_inv_cancel]
  rw [tie,e]
  exact mid_const ⟨0,zero_brick⟩ 1

end

/-! ## All levels -/

section
variable [Extra] {N : Type} [Fintype N] [DecidableEq N] (A : Finset Axis) (m : ℕ)
  (x x' : Cell → Uni N) (k : (Axis → ℤ) → Uni N)

/-- The lines of level j. -/
def knits : ℕ → (Cell → Uni N) → Cell → Uni N
  | 0,x => x
  | j+1,x => knit A m (knits j x)

/-- The averages of the maps k at level j. -/
def ties : ℕ → (Axis → ℤ) → Uni N
  | 0 => k
  | j+1 => tie A m (knits A m j x) (knits A m j x') (ties j)

theorem knits_regauge (h : (Axis → ℤ) → Uni N) (j : ℕ) :
    knits A m j (regauge h x) = regauge (fun y => h (wide m ^ j • y)) (knits A m j x) := by
  induction j with
  | zero => simp only [knits,pow_zero,one_smul]
  | succ j ih =>
    rw [knits,ih,knit_regauge]
    simp only [smul_smul,← pow_succ]
    rfl

theorem ties_regauge (h h' : (Axis → ℤ) → Uni N) (j : ℕ) (y : Axis → ℤ) :
    ties A m (regauge h x) (regauge h' x') (fun v => h v * k v * (h' v)⁻¹) j y =
      h (wide m ^ j • y) * ties A m x x' k j y * (h' (wide m ^ j • y))⁻¹ := by
  induction j generalizing y with
  | zero => simp only [ties,pow_zero,one_smul]
  | succ j ih =>
    rw [ties,knits_regauge,knits_regauge,funext ih,tie_regauge]
    simp only [smul_smul,← pow_succ]
    rfl

theorem knits_shift (w : Axis → ℤ) (j : ℕ) :
    knits A m j (shift (wide m ^ j • w) x) = shift w (knits A m j x) := by
  induction j generalizing w with
  | zero => simp only [knits,pow_zero,one_smul]
  | succ j ih => rw [knits,pow_succ,mul_smul,ih,knit_shift,knits]

theorem ties_shift (w : Axis → ℤ) (j : ℕ) (y : Axis → ℤ) :
    ties A m (shift (wide m ^ j • w) x) (shift (wide m ^ j • w) x')
      (fun v => k (v + wide m ^ j • w)) j y = ties A m x x' k j (y + w) := by
  induction j generalizing w y with
  | zero => simp only [ties,pow_zero,one_smul]
  | succ j ih =>
    simp only [pow_succ,mul_smul]
    rw [ties,knits_shift,knits_shift,funext (ih (wide m • w)),tie_shift,ties]

theorem knits_reflect (a : Axis) (j : ℕ) :
    knits A m j (reflectAlong a x) = reflectAlong a (knits A m j x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [knits,ih,knit_reflect,knits]

theorem ties_reflect (a : Axis) (j : ℕ) (y : Axis → ℤ) :
    ties A m (reflectAlong a x) (reflectAlong a x') (fun v => k (negate a v)) j y =
      ties A m x x' k j (negate a y) := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih => rw [ties,knits_reflect,knits_reflect,funext ih,tie_reflect,ties]

theorem ties_inv (j : ℕ) (y : Axis → ℤ) :
    ties A m x' x (fun v => (k v)⁻¹) j y = (ties A m x x' k j y)⁻¹ := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih => rw [ties,funext ih,tie_inv,ties]

theorem ties_self (j : ℕ) (y : Axis → ℤ) : ties A m x x (fun _ => 1) j y = 1 := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih => rw [ties,funext ih,tie_self]

end

end
end Theory.WilsonMesh
