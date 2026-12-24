import math.WilsonCayley
import math.WilsonAxialLaw

/-!
# The field of unitary matrices

A configuration of the lattice theory gives a field of unitary matrices on the links (`field`). The
constructions below are made for arbitrary fields of unitary matrices. Here are the notions which
are common to them: the next slice along an axis, carried back along the links of this axis
(`next`), the reflection of a slab (`turnSlab`), and functions of finitely many links (`Needs`).
-/

set_option autoImplicit false

namespace Theory.WilsonField
open MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonFrobenius
noncomputable section

section
variable {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]

/-- The unitary matrix of a group element. -/
def up (R : Colour G N) : G →* Uni N where
  toFun g := ⟨R.ρ g,Matrix.mem_unitaryGroup_iff'.mpr (star_mul_self R g)⟩
  map_one' := Subtype.ext (map_one R.ρ)
  map_mul' g h := Subtype.ext (map_mul R.ρ g h)

theorem up_val (R : Colour G N) (g : G) : (up R g : Matrix N N ℂ) = R.ρ g := rfl

theorem up_cont (R : Colour G N) : Continuous (up R) := R.cont.subtype_mk _

end

section
variable [Extra] {H A B : Type}

/-- The function f depends only on the links which satisfy p, and only on finitely many of them. -/
def Needs (p : Cell → Prop) (f : (Cell → H) → A) : Prop :=
  ∃ s : Finset Cell, (∀ e ∈ s, p e) ∧ ∀ x y, (∀ e ∈ s, x e = y e) → f x = f y

variable [Group H]

/-- The next slice along the axis a, carried back along the links of this axis. -/
def next (a : Axis) (y : Cell → H) : Cell → H := regauge (fun v => y (v,a)) (shift (unit a) y)

theorem next_apply (a : Axis) (y : Cell → H) (e : Cell) :
    next a y e = y (e.1,a) * y (e.1 + unit a,e.2) * (y (e.1 + unit e.2,a))⁻¹ := rfl

/-- The reflection of the slab 0 ≤ x_a ≤ r. -/
def turnSlab (a : Axis) (r : ℕ) (x : Cell → H) : Cell → H := reflectAlong a (shift (r • unit a) x)

/-- The links of the slab 0 ≤ x_a ≤ r. -/
def InSlab (a : Axis) (r : ℕ) (e : Cell) : Prop := 0 ≤ e.1 a ∧ e.1 a ≤ r ∧ (e.2 = a → e.1 a < r)

end

/-- Continuous functions of the configuration are integrable. -/
theorem cont_int {Ω E : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [NormedAddCommGroup E] [SecondCountableTopologyEither Ω E]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → E} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  (R : Colour G N)

/-- The field of unitary matrices of a configuration. -/
def field (x : Cell → G) : Cell → Uni N := fun e => up R (x e)

theorem field_cont : Continuous (field R) :=
  continuous_pi fun e => (up_cont R).comp (continuous_apply e)

theorem field_shift (v : Axis → ℤ) (x : Cell → G) : field R (shift v x) = shift v (field R x) := rfl

theorem field_regauge (h : (Axis → ℤ) → G) (x : Cell → G) :
    field R (regauge h x) = regauge (fun v => up R (h v)) (field R x) := by
  funext e
  simp only [field,regauge_apply,map_mul,map_inv]

theorem field_reflect (a : Axis) (x : Cell → G) :
    field R (reflectAlong a x) = reflectAlong a (field R x) := by
  funext e
  unfold field reflectAlong
  split_ifs
  · exact map_inv _ _
  · rfl

theorem field_turnSlab (a : Axis) (r : ℕ) (x : Cell → G) :
    field R (turnSlab a r x) = turnSlab a r (field R x) := field_reflect R a _

theorem field_next (a : Axis) (x : Cell → G) : field R (next a x) = next a (field R x) :=
  field_regauge R _ _

end

end
end Theory.WilsonField
