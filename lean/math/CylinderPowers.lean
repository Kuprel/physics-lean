import math.CylinderPackets
import math.WordTensor

/-!
# The independently generated scalar sectors

The boundary constituent is a free dimension-one packet on the cylinder.
A dimension-d insertion creates its d-fold symmetric tensor. The bulk
sector has a separate vacuum and a single field with a radial tower.
No identification between the two ambient Hilbert spaces is used.
-/
namespace Theory.Cylinder
noncomputable section
set_option autoImplicit false
open WordTensor ExchangeSpace DiagonalEnergy
open scoped InnerProductSpace ComplexConjugate

abbrev One := Modes ℕ
abbrev Interior := WithLp 2 (ℂ × Modes (ℕ × ℕ))

/-- The arbitrary choice of an orthonormal basis only writes tensor
coordinates. It is internal to the boundary construction. -/
def alphabet : Set One := (exists_hilbertBasis ℂ One).choose

def coordinates : HilbertBasis alphabet ℂ One :=
  (exists_hilbertBasis ℂ One).choose_spec.choose

abbrev Boundary := ↥(sector alphabet 1)

variable {M : Type}

def power (d : ℕ) (v : Space M) : Full M := tensor (List.replicate d v)

theorem power_at (d : ℕ) (v : Space M) (w : List M) :
    power d v w = if w.length = d then (w.map v).prod else 0 := by
  induction d generalizing w with
  | zero =>
    cases w with
    | nil => simp [power, WordTensor.vacuum]
    | cons a w =>
      rw [power, length_support _ _ (by simp)]
      simp
  | succ d ih =>
    cases w with
    | nil =>
      rw [power, length_support _ _ (by simp)]
      simp
    | cons a w =>
      rw [power, List.replicate_succ, eval_cons, ← power, ih]
      simp [mul_ite]

theorem power_exchange (d : ℕ) (v : Space M) : power d v ∈ sector M 1 := by
  intro p a b q
  rw [power_at, power_at, one_mul]
  simp [mul_left_comm]

theorem power_inner (d : ℕ) (v w : Space M) :
    ⟪power d v, power d w⟫_ℂ = ⟪v,w⟫_ℂ ^ d := by
  classical
  induction d with
  | zero =>
    rw [power, power, List.replicate_zero, List.replicate_zero,
      tensor, ket, lp.inner_single_left, lp.single_apply_self]
    simp
  | succ d ih =>
    simp only [power, List.replicate_succ, tensor, product, pow_succ']
    rw [← power, ← power, ih]

def composite (d : ℕ) (s : Site) : Boundary :=
  ⟨power d (coordinates.repr (free s)), power_exchange _ _⟩

theorem composite_inner (d : ℕ) (s t : Site) :
    ⟪composite d s,composite d t⟫_ℂ = kernel s t ^ d := by
  change ⟪power d _, power d _⟫_ℂ = _
  rw [power_inner, LinearIsometryEquiv.inner_map_map, free_inner]

def empty : Boundary := ⟨tensor [], by
  intro p a b q
  rw [length_support _ _ (by simp), length_support _ _ (by simp), mul_zero]⟩

theorem empty_norm : ⟪empty,empty⟫_ℂ = 1 :=
  (power_inner 0 (0 : Space alphabet) 0).trans (pow_zero _)

private theorem empty_power (d : ℕ) (v : Space M) :
    ⟪tensor [], power (d+2) v⟫_ℂ = 0 := by
  classical
  rw [tensor, ket, lp.inner_single_left, power_at, ite_eq_right (by simp), inner_zero_right]

theorem empty_orthogonal (p : ℕ) (s : Site) : ⟪empty,composite (p+2) s⟫_ℂ = 0 :=
  empty_power p (coordinates.repr (free s))

/-- None is the vacuum. The center z = 0 is the lowest excited state. -/
def interior (p : ℕ) : Option Site → Interior
  | none => WithLp.toLp 2 (1,0)
  | some s => WithLp.toLp 2 (0,bulk p s)

def boundary (p : ℕ) : Option Site → Boundary
  | none => empty
  | some s => composite (p+2) s

def gramValue (p : ℕ) : Option Site → Option Site → ℂ
  | none, none => 1
  | some s, some t => kernel s t ^ (p+2)
  | _, _ => 0

theorem interior_gram (p : ℕ) (s t : Option Site) :
    ⟪interior p s,interior p t⟫_ℂ = gramValue p s t := by
  cases s <;> cases t <;>
    simp [interior, WithLp.prod_inner_apply, gramValue, bulk_inner, RCLike.inner_apply]

private theorem orthogonal_swap {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u v : E} (h : ⟪u,v⟫_ℂ = 0) : ⟪v,u⟫_ℂ = 0 :=
  inner_eq_zero_symm.mp h

theorem boundary_gram (p : ℕ) (s t : Option Site) :
    ⟪boundary p s,boundary p t⟫_ℂ = gramValue p s t := by
  cases s with
  | none =>
    cases t with
    | none => exact empty_norm
    | some t => exact empty_orthogonal p t
  | some s =>
    cases t with
    | none =>
      exact orthogonal_swap (E := Boundary) (u := empty) (v := composite (p+2) s)
        (empty_orthogonal p s)
    | some t => exact composite_inner _ _ _

theorem matched (p : ℕ) (s t : Option Site) :
    ⟪interior p s,interior p t⟫_ℂ = ⟪boundary p s,boundary p t⟫_ℂ := by
  rw [interior_gram, boundary_gram]

end
end Theory.Cylinder
