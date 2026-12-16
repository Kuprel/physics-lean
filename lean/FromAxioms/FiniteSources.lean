import FromAxioms.FiniteLaboratories
import FromAxioms.FiniteControls
import FromAxioms.FiniteRecords

/-!
# Finite quantum theory from the numbered operational sources

The data are a family of finite real state spans, an operations family
on them, real probability tables and a finite list of bit tests.
The conclusion refers to these same states, tests and devices. The
calibrations in A11 and A14 are universally quantified. Their existence
is proved in the construction, so neither premise supplies a chart.
-/
namespace FromAxioms
noncomputable section
open Set StateCount QuantumTheory Laboratory Reconstruction SourceNode
open ManyTables ThreeDimensions PairFromModel QubitFromModel
open scoped Matrix.Norms.Elementwise

variable {F : ℕ → System.{0}} (O : Family F) (d : FiniteData F)

namespace SourceNode
/-- A7 requires a genuine bit. A singleton can pass every separation test. -/
def A7.distinct : Prop := Nontrivial (O 2).states

/-- A10 in the measured probability span. The origin is chosen so
that reversible changes act linearly. The group uses actual devices. -/
def A10.centered (r : ReferenceBit.{0} F) : Prop :=
  ∃ c : r.Reduction, ∃ ρ : (O 2).changesˣ →* (c.plane →L[ℝ] c.plane),
    A10.actual ⟨r,c⟩ ρ
end SourceNode

namespace FiniteData
variable (a1 : A1.weighted O d) (a4 : A4.marginals O d)
  (a5 : A5.ports O d) (a6 : A6.frequencies O d) (a9 : A9.weighted O d)
local notation "D₀" => devices O d a1 a4 a5 a6 a9
local notation "L₀" => labs O d a1 a4 a5 a6 a9

/-- Use the reference bit of the actual pair experiment in A7 and A8. -/
def comparison := LaboratoryPairs.experiment D₀
  (units O d a1 a4 a5 a6 a9 (a := 2) (b := 2) (by decide) (by decide))

local notation "E₀" => comparison O d a1 a4 a5 a6 a9
variable {n : ℕ} (p : Fin n → (O 2).effects)
  (distinct : A7.distinct O)
  (a7 : A7 (comparison O d a1 a4 a5 a6 a9) p)
  (a8 : A8 (comparison O d a1 a4 a5 a6 a9) p)

def reference : ReferenceBit.{0} F where
  T := tomography O d a9
  L := L₀
  D := D₀
  A := (observed D₀ 2).states
  J := (observed D₀ 4).states
  P := (O 2).effects
  U := (O 2).effects
  E := E₀
  n := n
  tests := p
  p i := (p i).val
  reads _ _ := rfl
  a7 := a7
  a8 := a8
  distinct := by rw [same O d a1 a4 a5 a6 a9]; exact distinct

local notation "R₀" => reference O d a1 a4 a5 a6 a9 p distinct a7 a8

set_option maxHeartbeats 800000 in
/-- No test closure, device presentation, dimension count or comparison
with quantum probabilities occurs as an additional premise. The bit
and pair use one fixed sector and the same physical changes as O. -/
theorem finite_quantum_reconstruction
    (a2 : A2.inverse (O 4)) (a3 : ∀ n, 1 ≤ n → A3 (O n))
    (cells : ∀ k, ∀ hk : 1 ≤ k, ∀ e ∈ (O k).effects, ∀ f ∈ (O 2).effects,
      A6 (O (k*2)) (JointOutcomes.table L₀ hk (by decide) e f))
    (grouping : A6.complete O)
    (a10 : A10.centered O R₀)
    (bitMotion : ∀ (m : Measurements.{0} F) (ρ : (O 2).changesˣ →* (m.Space →L[ℝ] m.Space)),
      observed m.D = O → A10.actual m ρ → A11 ρ m.reduction.states (fun _ => ()))
    (pairMotion : ∀ s : Apparatus.{0} F Unit (O 2).changesˣ (O 4).changesˣ,
      observed s.m.D = O → (∀ a b ha hb, (s.m.T a b ha hb).table = d.table a b) →
      ∀ K, Coordinates s.model K → A11 (PairOperators.linear (s.model.changes K))
        (s.model.states K) (fun _ => ()))
    (a12 : A12 (O 2)) (a13 : A13.sites (tables L₀) O)
    (a14 : ∀ s : Apparatus.{0} F Unit (O 2).changesˣ (O 4).changesˣ,
      observed s.m.D = O → (∀ a b ha hb, (s.m.T a b ha hb).table = d.table a b) →
      ∀ K, Coordinates s.model K → ∀ J, PairGates.Orientation J →
        ⇑J '' s.model.states K = TwoBits.qubitPairs →
        A14 (tables s.m.L) (observed s.m.D)
          (SiteAxes.sites s.m.reduction.chart s.m.reduction.shape.2 K J)
          (s.model.changes K) J)
    (omissions : TestExtension.Subspaces O) (nested : A18.nested O) :
    (F 2).count = 4 ∧ ∀ N, 1 ≤ N → Reconstructed O N := by
  obtain ⟨c,ρ,closed⟩ := a10
  let m : Measurements F := ⟨R₀,c⟩
  have original : observed m.D = O := same O d a1 a4 a5 a6 a9
  have records : JointOutcomes.Available m.D := by
    intro k hk
    refine ⟨units O d a1 a4 a5 a6 a9 hk (by decide),?_⟩
    intro e he f hf
    change A6 (observed m.D (k*2)) (JointOutcomes.table L₀ hk (by decide) e f)
    rw [original]
    exact cells k hk e he f hf
  let s := FiniteControls.apparatus m (by rw [original]; exact a12) records ρ (fun _ => ())
    (by rw [original]; exact a2) (by rw [original]; exact a3)
    closed (bitMotion m ρ original closed) (by rw [original]; exact a13)
    (by rw [original]; exact omissions) (by rw [original]; exact nested)
  have eq : observed s.m.D = O := original
  have matched : ∀ a b ha hb, (s.m.T a b ha hb).table = d.table a b := fun _ _ _ _ => rfl
  let E : Experiments F Unit (O 2).changesˣ (O 4).changesˣ := {
    toApparatus := s
    pairLabel := fun _ _ => ()
    pairA11 := pairMotion s eq matched
    ports := fun K hk J ho hj => FiniteRecords.ports s K hk J
      (by rw [eq]; exact grouping) (a14 s eq matched K hk J ho hj) }
  obtain ⟨dim,levels⟩ := Reconstruction.quantum_theory E
  constructor
  · change Module.finrank ℝ E.m.Space = 3 at dim
    rw [System.count,(PairTables.bitEquiv E.m.reduction.chart E.m.reduction.shape.2).finrank_eq,
      Module.finrank_prod,Module.finrank_self,dim]
  · rw [← original]
    exact levels

end FiniteData
end
end FromAxioms
