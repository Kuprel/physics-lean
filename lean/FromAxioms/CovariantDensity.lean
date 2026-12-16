import FromAxioms.NoetherPotential

/-!
# The variational identity for a covariant gravitational density

Use a first-order presentation with a connection and any finite family
of tensor components. The latter can include the metric and multipliers
for metric compatibility and torsion. A connection enters through its
value and curvature. The coefficients below are the value and first
partials of the density on a background, including the volume factor.

Infinitesimal general covariance means that the variation under every
local vector field is the Lie derivative of a density. The field equations
are the Euler equations for the independent components. Neither a conserved
current nor an expression for its potential is part of these hypotheses.
-/

namespace FromAxioms.CovariantDensity
noncomputable section
open NoetherPotential

variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A] {ι : Type*} [Fintype ι]
  (D : Chart n A)

/-- First partials with respect to fields and their coordinate gradients. -/
structure Partials (n : ℕ) (ι A : Type*) where
  value : ι → A
  grad : Fin n → ι → A

namespace Partials

variable (P : Partials n ι A) (h : ι → A)

def vary := ∑ i, (P.value i * h i + ∑ a, P.grad a i * D.d a (h i))

def potential (a : Fin n) := ∑ i, P.grad a i * h i

def euler (i : ι) := P.value i - ∑ a, D.d a (P.grad a i)

theorem variation :
    P.vary D h = ∑ i, P.euler D i * h i + div D (P.potential h) := by
  unfold vary euler div potential
  simp only [map_sum,Derivation.leibniz,smul_eq_mul]
  rw [Finset.sum_comm (f := fun a i => P.grad a i * D.d a (h i) + h i * D.d a (P.grad a i)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem on_shell (he : ∀ i, P.euler D i = 0) : P.vary D h = div D (P.potential h) := by
  simp [P.variation D h,he]

end Partials

abbrev Slot (n : ℕ) := Fin n × Fin n × Fin n
abbrev Conn (n : ℕ) (A : Type*) := Slot n → A
abbrev Riem (n : ℕ) (A : Type*) := Fin n → Fin n → Fin n → Fin n → A

/-- Slot (b,i,j) stands for Γⁱ_bj. K a b i j multiplies δRⁱ_jab.
The algebraic connection terms are included in N. -/
def connection (K : Riem n A) (N : Conn n A) : Partials n (Slot n) A :=
  ⟨N,fun a s => K a s.1 s.2.1 s.2.2 - K s.1 a s.2.1 s.2.2⟩

omit [Algebra ℝ A] in
theorem curvature_gradient (K : Riem n A) (N : Conn n A)
    (V : Fin n → Conn n A) :
    (∑ a, ∑ s, (connection K N).grad a s * V a s) =
    ∑ a, ∑ b, ∑ i, ∑ j, K a b i j * (V a (b,i,j) - V b (a,i,j)) := by
  simp only [connection,Fintype.sum_prod_type,sub_mul,mul_sub,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun a b => ∑ i, ∑ j, K b a i j * V a (b,i,j))]

/-- The part of the Lie derivative of the connection below second order. -/
def transport (Γ : Conn n A) (ξ : Vec n A) (s : Slot n) :=
  let (b,i,j) := s
  ∑ r, (D.d r (Γ s) * ξ r + Γ (r,i,j) * D.d b (ξ r) +
    Γ (b,i,r) * D.d j (ξ r) - Γ (b,r,j) * D.d r (ξ i))

def lie (Γ : Conn n A) (ξ : Vec n A) (s : Slot n) :=
  D.d s.1 (D.d s.2.2 (ξ s.2.1)) + transport D Γ ξ s

theorem transport_first (Γ : Conn n A) (s : Slot n) :
    First D (fun ξ => transport D Γ ξ s) := by
  rcases s with ⟨b,i,j⟩
  unfold transport
  apply First.sum
  intro r
  exact (((First.mul _ (First.value D r)).add (First.mul _ (First.partialD D r b))).add
    (First.mul _ (First.partialD D r j))).sub (First.mul _ (First.partialD D i r))

/-- Local first variation of a Lagrangian density in tensor fields and curvature. -/
structure Theory (n : ℕ) (ι A : Type*) where
  L : A
  Γ : Conn n A
  tensor : Partials n ι A
  N : Conn n A
  K : Riem n A
  tensorLie : Vec n A → ι → A

namespace Theory

variable (T : Theory n ι A)

def conn := connection T.K T.N

def variation (ξ : Vec n A) :=
  T.tensor.vary D (T.tensorLie ξ) + T.conn.vary D (lie D T.Γ ξ)

def Covariant : Prop := ∀ ξ, T.variation D ξ = div D (fun a => T.L * ξ a)

def OnShell : Prop := (∀ i, T.tensor.euler D i = 0) ∧ (∀ s, T.conn.euler D s = 0)

def current (ξ : Vec n A) (a : Fin n) :=
  T.tensor.potential (T.tensorLie ξ) a + T.conn.potential (lie D T.Γ ξ) a - T.L * ξ a

theorem conserved (hc : T.Covariant D) (he : T.OnShell D) (ξ : Vec n A) :
    div D (T.current D ξ) = 0 := by
  have h := hc ξ
  rw [variation,Partials.on_shell _ _ _ he.1,Partials.on_shell _ _ _ he.2] at h
  unfold div current
  simp only [map_sub,map_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  exact sub_eq_zero.mpr h

end Theory

end
end FromAxioms.CovariantDensity
