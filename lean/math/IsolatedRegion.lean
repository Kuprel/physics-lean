import math.MovingCut
import math.CircuitMass
import math.LatticeBalance

/-!
# One isolation criterion for flux, local charge and entanglement

Vanishing net flux for every integer edge assignment characterizes unions
of components. A region of this kind has zero total charge rate in the
interacting gauge model. Even conditioning on arbitrary measured bits
cannot create entanglement between its two sides from the vacuum.
-/

noncomputable section

namespace Theory.FluxGraph

variable {V E : Type*} (G : FluxGraph V E)

/-- Membership in the region is constant along each edge. -/
def Isolated (S : Finset V) : Prop := ∀ e, G.src e ∈ S ↔ G.dst e ∈ S

variable [DecidableEq V] [Fintype E] {S : Finset V}

theorem isolated_flux (h : G.Isolated S) {R : Type*} [AddCommGroup R] (a : E → R) :
    ∑ x ∈ S, G.boundary a x = 0 := by
  rw [G.cut]
  exact Finset.sum_eq_zero fun e _ => by simp only [h e, sub_self]

/-- Probe each edge by one unit of flux. -/
theorem isolated_iff_flux [DecidableEq E] :
    G.Isolated S ↔ ∀ a : E → ℤ, ∑ x ∈ S, G.boundary a x = 0 := by
  refine ⟨fun h => G.isolated_flux h, fun h e => ?_⟩
  have he := h (Pi.single e 1)
  simp only [G.boundary_single, Finset.sum_sub_distrib] at he
  by_cases hs : G.src e ∈ S <;> by_cases ht : G.dst e ∈ S <;> simp_all

end Theory.FluxGraph

namespace Theory.BranchEntropy
open Matrix
open scoped Matrix.Norms.L2Operator

theorem minEntropy_nonneg {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (M : Matrix I J ℂ) (hw : 0 < weight M) : 0 ≤ minEntropy (background M) := by
  have hn := Tail.psd_norm_le_trace (background_psd M)
  rw [background_trace M hw, Complex.one_re] at hn
  exact neg_nonneg.mpr (Real.logb_nonpos (by norm_num) (norm_nonneg _) hn)

namespace Circuit
variable {V E : Type*} {G : FluxGraph V E} {P Q S : Finset V}

theorem isolated_iff_boundary [DecidableEq V] [Fintype V] :
    G.Isolated S ↔ boundary G S = ∅ := by
  classical
  constructor
  · intro h
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hs, y, hy, e, he⟩ := Finset.mem_filter.mp hx
    apply hy
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (h e).mp hs
    · exact (h e).mpr hs
  · intro h e
    have no : ∀ u ∈ S, ∀ v, linked G u v → v ∈ S := by
      intro u hu v hv
      by_contra h'
      have hb : u ∈ boundary G S := Finset.mem_filter.mpr ⟨hu,v,h',hv⟩
      simp [h] at hb
    exact ⟨fun hs => no _ hs _ ⟨e,Or.inl ⟨rfl,rfl⟩⟩,
      fun ht => no _ ht _ ⟨e,Or.inr ⟨rfl,rfl⟩⟩⟩

variable [DecidableEq V] [Fintype V]

theorem entropy_zero (h : G.Isolated S) (hp : P ⊆ S) (hq : Disjoint Q S)
    (ls : List (Layer G)) (x : Word V)
    (hw : 0 < weight (branch P Q (evolve ls vacuum) x)) :
    minEntropy (Born.average (branch P Q (evolve ls vacuum) x)) = 0 := by
  rw [Born.average_eq]
  refine le_antisymm ?_ (minEntropy_nonneg _ hw)
  simpa [isolated_iff_boundary.mp h] using entropy_moving_cut hp hq ls x hw

end Circuit
end Theory.BranchEntropy

namespace Theory.LatticeGauge.Couplings
open OneParticle QuantumField
variable {V E P W : Type*} [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype V] [Fintype P]
  {G : FluxGraph V E} (C : Couplings G P) [AddCommGroup W] [Module ℂ W] (D : Modes V W)

/-- In any union of components the integrated charge is conserved,
including in the presence of flux-raising magnetic terms. -/
theorem isolated_charge (h : D.CurrentLaw) {S : Finset V} (hs : G.Isolated S) :
    ∑ x ∈ S, rate (C.H D) (density D x) = 0 := by
  simp_rw [C.continuity D h]
  exact G.isolated_flux hs _

end Theory.LatticeGauge.Couplings
