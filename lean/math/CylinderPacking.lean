import math.ScalarFamily
import math.CylinderSinglet

/-!
# Scalar mode sums and the full tower of local singlet words

The AdS modes have dimension two. The constituent modes have dimension
one. The comparison works at arbitrary packet radii, angular directions
and real insertion times. The observable family is made of preparation
transitions on the generated sector.
-/
namespace Theory.Cylinder.Packing
noncomputable section
set_option autoImplicit false
open PacketFamily HamiltonianDictionary ScalarFamily BosonPermanent Filter Topology
open Singlet (Point)
open scoped InnerProductSpace

abbrev Words := Word Point

def boundary (N : ℕ) := ScalarFamily.field (N^2-1) Singlet.field

def corrected (N : ℕ) := ScalarFamily.scalar (N^2-1) Singlet.scalar Singlet.field

theorem grows : Tendsto (fun N : ℕ => N^2-1) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (k+1)] with N n
  have h : N ≤ N^2 := by nlinarith
  omega

theorem matching_grams {N : ℕ} (h : 2 ≤ N) (p q : Words) :
    ⟪corrected N p,corrected N q⟫_ℂ = ⟪boundary N p,boundary N q⟫_ℂ :=
  matching (Singlet.positive h) Singlet.square p q

theorem free_limit (p : Words) : Tendsto (fun N => corrected N p) atTop
    (𝓝 (ScalarFamily.free Singlet.scalar (Modes ℕ) p)) :=
  (converges Singlet.scalar Singlet.field p).comp grows

theorem products (p q : Words) : Tendsto (fun N => ⟪boundary N p,boundary N q⟫_ℂ)
    atTop (𝓝 ⟪sym (Singlet.scalar ∘ p.2),sym (Singlet.scalar ∘ q.2)⟫_ℂ) :=
  (limit_inner Singlet.square p q).comp grows

theorem permanent_limit {k : ℕ} (p q : Fin k → Point) :
    Tendsto (fun N => ⟪boundary N ⟨k,p⟩,boundary N ⟨k,q⟩⟫_ℂ)
      atTop (𝓝 (∑ σ : Equiv.Perm (Fin k), ∏ i,
        ⟪Singlet.field (p i),Singlet.field (q (σ i))⟫_ℂ^2)) := by
  simpa only [sym_inner,permanent,Function.comp_apply,Singlet.square] using products ⟨k,p⟩ ⟨k,q⟩

theorem dictionary {N : ℕ} (h : 2 ≤ N) :
    UnsolvedTargets.duality (state (corrected N) vac) (state (boundary N) vac)
      (action (flow (stationary_scalar (Singlet.positive h) Singlet.square Singlet.stationary)))
      (action (flow (stationary_field (N^2-1) Singlet.stationary)))
      (fun i => transition (corrected N) i) (fun i => transition (boundary N) i)
      (amplitude (stationary_scalar (Singlet.positive h) Singlet.square Singlet.stationary) vac)
      (amplitude (stationary_field (N^2-1) Singlet.stationary) vac) :=
  ScalarFamily.dictionary (Singlet.positive h) Singlet.square Singlet.stationary

end
end Theory.Cylinder.Packing
