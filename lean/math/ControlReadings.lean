import math.ControlAssumptions
import math.OrderedLaboratories

/-!
# Recovering control paths from probabilities

For a closed image, a separating list of probabilities after each control
determines the operator topology. If the original device topology is
induced by these readings, even a nonfaithful presentation admits a
continuous section fixing the identity. A finer topology on the device
names need not allow this.
-/
namespace Theory.ControlReadings
noncomputable section
open Set Topology ControlAssumptions ObservableControls Symmetries

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ρ : G →* (V →L[ℝ] V)) {S : Set V}

section Device
variable [TopologicalSpace G]

/-- Choose the identity over the identity and any representative elsewhere.
Continuity follows because the topology records only the observed action. -/
theorem section_of_inducing (obs : IsInducing ρ) :
    ∃ s : range ρ → G, Continuous s ∧ s ⟨1,1,map_one ρ⟩ = 1 ∧
      ∀ u : range ρ, ρ (s u) = u.val := by
  classical
  let s (u : range ρ) : G := if u.val = 1 then 1 else Classical.choose u.property
  have eq (u : range ρ) : ρ (s u) = u.val := by
    unfold s
    split
    · exact (map_one ρ).trans (by symm; assumption)
    · exact Classical.choose_spec u.property
  refine ⟨s,obs.continuous_iff.mpr ?_,by simp [s],eq⟩
  rw [show ρ ∘ s = Subtype.val from funext eq]
  exact continuous_subtype_val

theorem lifts (obs : IsInducing ρ) : Lifts ρ := by
  obtain ⟨s,cont,one,rep⟩ := section_of_inducing ρ obs
  intro u path
  exact ⟨s u,one ▸ path.map cont,rep u⟩
end Device

variable [FiniteDimensional ℝ V] {n : ℕ} (p : Fin n → V →ᵃ[ℝ] ℝ)

/-- The readings from the original separating tests after a given operation. -/
def readings (S : Set V) (u : range ρ) (x : S) (i : Fin n) : ℝ := p i (u.val x)

variable (stable : ∀ g, ρ g '' S = S) (shape : FiniteShape S)
    (sep : InjOn (fun y i => p i y) S)

section Original
variable [TopologicalSpace G]
include stable shape sep

omit stable shape sep [FiniteDimensional ℝ V] in
/-- Distinguish device names by their action on the states. -/
theorem faithful [T0Space G]
    (measured : IsInducing (readings ρ p S ∘ rangeFactorization ρ)) :
    Function.Injective ρ := by
  intro g h eq
  exact measured.injective (congrArg (readings ρ p S) (Subtype.ext eq))
end Original

/-- All three control hypotheses for the observable presentation.
No topology on the original group is involved. -/
theorem realized_controls (invariant : ∀ g, ρ g '' S = S) :
    Continuous (action ρ invariant) ∧
      (∀ x, Continuous fun g => action ρ invariant g x) ∧
      Function.Injective (action ρ invariant) := by
  have cont := continuous_action ρ invariant
  exact ⟨cont,fun _ => cont.clm_apply continuous_const,
    fun _ _ h => (identification ρ invariant).symm.injective (Subtype.ext h)⟩
end
end Theory.ControlReadings
