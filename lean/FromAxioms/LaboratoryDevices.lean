import FromAxioms.OperationalEntropy
import FromAxioms.NoisyBell
import FromAxioms.Measurement
import FromAxioms.ContinuousLift
import FromAxioms.PartOnePremises

/-!
# Experiments with the reconstructed preparations and changes

The two record writers illustrate the freedom to choose an instrument.
The original preparation on which they disagree comes from the same
coordinate map as the preparations on which we compare their odds.
-/
namespace FromAxioms.LaboratoryDevices
open Matrix StateCount Reconstruction ModelOperations OperationalEntropy
  PartOnePremises Composite Measurement KadisonWigner
open scoped ComplexOrder
noncomputable section

variable {F : ℕ → System} {V G H : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] (E : Experiments F V G H)
local notation "O" => observed E.D

theorem disturbance :
    ∃ L : (F 2).Space →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ, Identifies (O 2) L ∧
    ∃ P K : Bool → Matrix (Fin 2) (Fin 2) ℂ, Projective P ∧
      (writer P)ᴴ * writer P = 1 ∧ (writer K)ᴴ * writer K = 1 ∧
      (∀ x ∈ (O 2).states, ∀ i, ptraceA (record K (L x)) i i = ptraceA (record P (L x)) i i) ∧
      ∃ x ∈ (O 2).states, ptraceA (record P (L x)) true true = 1 ∧
        conditioned K (L x) true ≠ conditioned P (L x) true := by
  obtain ⟨L,h⟩ := coordinates E (show 1 ≤ 2 by decide)
  obtain ⟨P,K,hP,p,k,odds,X,hx,ht,one,diff⟩ := same_odds_different_states
  obtain ⟨x,s,rfl⟩ := h.states.surjOn (show X ∈ StateAutomorphisms.densities _ from ⟨hx,ht⟩)
  exact ⟨L,h,P,K,hP,p,k,fun x _ => odds (L x),x,s,one,diff⟩

open NoisyBell in
theorem noisy (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    ∃ L : (F 4).Space →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ, Identifies (O 4) L ∧
    ∃ x ∈ (O 4).states, let X := label (finProdFinEquiv (m := 2) (n := 2)) (L x)
                        X = state v ∧ (2 < |(X * settings).trace.re| ↔ 1 / √2 < v) := by
  obtain ⟨L,h,x,hx,eq⟩ := prepare E (show 1 ≤ 4 by decide)
    (finProdFinEquiv (m := 2) (n := 2)) (Y := state v) (density v hv hv')
  exact ⟨L,h,x,hx,eq,by rw [eq]; exact violation v hv⟩

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The group law is deduced from composition and frame symmetry. Only the laboratory
readings have to vary continuously. -/
theorem lift (hn : 1 ≤ N) (g : ℝ → ℝ → Module.End ℝ (F N).Space)
    (legal : ∀ t, g 0 t ∈ (O N).changes)
    (zero : ∀ x ∈ (O N).states, g 0 0 x = x)
    (comp : ∀ a b c, g b c * g a b = g a c) (s1 : TimeShift g)
    (prob : ∀ x ∈ (O N).states, ∀ e ∈ (O N).effects, Continuous fun t => e (g 0 t x)) :
    ∃ C : (F N).Space →ₗ[ℝ] Mat, Identifies (O N) C ∧
    ∃ (W : ℝ → Mat) (D : Mat), D.IsHermitian ∧ Continuous W ∧
      (∀ t, (W t)ᴴ * W t = 1) ∧ (∀ s t, W (s+t) = W s * W t) ∧
      (∀ t, ∀ x ∈ (O N).states, C (g 0 t x) = conjN (W t) (C x)) ∧
      ∀ t i j, HasDerivAt (fun s => W s i j) ((-(Complex.I • D) * W t) i j) t := by
  obtain ⟨C,h⟩ := coordinates E hn
  refine ⟨C,h,ContinuousLift.hamiltonian h hn (g 0) legal zero ?_ prob⟩
  intro s t x _
  rw [group_law_of_TimeShift g comp s1]
  rfl

end
end FromAxioms.LaboratoryDevices
