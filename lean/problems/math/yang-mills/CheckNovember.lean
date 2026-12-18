import CheckReplicas
import problems.math.UnsolvedTargets

/-!
# Spectrum in the November Wilson construction

The existence input has exactly the public type of
YangMills.jointExistence in the November comparator at
c1bb5a5566b2bad9d593980d470439f815895317.

The vacuum, energy stability and nontriviality follow from the actual
continuum limit. The remaining dynamical estimate is stated separately.
This file does not import any challenge theorem or postulate the estimate.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open YangMills
variable {g : GaugeGroup} {C : WilsonFamily g}

section
/-- Exact type of the upstream theorem YangMills.jointExistence in
Comparators/Existence/Solution.lean. Only its public imports are needed here. -/
def NovemberExistence : Prop :=
  ∀ g : GaugeGroup, g.IsSimple →
    ∃ (free : Maxwell.Reference g) (run : Wilson.Construction g), run.Realizes free

/-- One of the actual volume refinements of a realizing construction.
No spectral or decay hypotheses enter this definition. -/
structure NovemberModel (G : {g : GaugeGroup // g.IsSimple}) where
  free : Maxwell.Reference G.val
  run : Wilson.Construction G.val
  realizes : run.Realizes free
  periods : ℕ → ℕ
  increasing : StrictMono periods

variable {G : {g : GaugeGroup // g.IsSimple}}

def NovemberModel.hierarchy (M : NovemberModel G) : Hierarchy M.run.family :=
  (M.run.refine M.periods M.increasing).hierarchy

theorem NovemberModel.limit (M : NovemberModel G) :
    ∃ (D : Wilson.WilsonData M.free M.run.family) (V : Wilson.PeriodPointTable M.run.family),
      Wilson.FixedPointReturns M.run.family V ∧
      Wilson.ContinuumLimit D V (M.periods ∘ (M.run.refine M.periods M.increasing).indices)
        M.hierarchy := by
  obtain ⟨D,V,fixed,k⟩ := M.realizes.2
  exact ⟨D,V,fixed,k M.periods M.increasing⟩

theorem NovemberModel.reconstructed (M : NovemberModel G) : M.hierarchy.Reconstructed := by
  obtain ⟨_,_,_,k⟩ := M.limit
  exact k.reconstruction

theorem NovemberModel.trace_test (M : NovemberModel G) :
    M.hierarchy.TraceTest ∧ TraceLinear M.hierarchy := by
  obtain ⟨_,_,_,k⟩ := M.limit
  exact ⟨k.trace,k.trace.linearInsertion⟩

theorem NovemberModel.nontrivial (M : NovemberModel G) : Excited M.hierarchy :=
  excited_state M.reconstructed M.trace_test.1 M.trace_test.2

theorem NovemberModel.spectrum_facts (M : NovemberModel G) :
    0 ∈ operatorEnergies M.hierarchy ∧ operatorEnergies M.hierarchy ⊆ Ici 0 ∧
    ∃ e ∈ operatorEnergies M.hierarchy, 0 < e := by
  have h := M.reconstructed
  rw [generator_spectrum h]
  exact ⟨vacuum_energy h,energy_nonneg h,(positive_iff_excited h).mpr M.nontrivial⟩

theorem november_models (construction : NovemberExistence)
    (G : {g : GaugeGroup // g.IsSimple}) (p : ℕ → ℕ) (hp : StrictMono p) :
    ∃ m : NovemberModel G, m.periods = p := by
  obtain ⟨B,R,a⟩ := construction G.val G.property
  exact ⟨⟨B,R,a,p,hp⟩,rfl⟩

/-- The spectral target for the November continuum comparator. -/
def NovemberTarget : Prop :=
  UnsolvedTargets.massGap NovemberModel (fun _ M => operatorEnergies M.hierarchy)

theorem november_iff :
    NovemberTarget ↔ ∀ G, ∃ m : NovemberModel G, CommonTime m.hierarchy := by
  unfold NovemberTarget UnsolvedTargets.massGap
  exact forall_congr' fun _ => exists_congr fun m =>
    generator_clauses m.reconstructed m.trace_test.1 m.trace_test.2


variable {T : Hierarchy C}

theorem expectation_continuous (P : Reconstruction.Phases T) (w : Word T) :
    Continuous fun i => expectation (P.phaseTheory i).2 w := by
  let v := fun i : Fin w.length => (w.get i).1
  let tests := fun i : Fin w.length => (w.get i).2
  obtain ⟨f,hf,_⟩ := (P.source T.selected).tensor w.length v tests
  have eq (i : T.Character) : expectation (P.phaseTheory i).2 w =
      (P.source i).surface w.length v f := by
    obtain ⟨q,hq,b⟩ := (P.source i).tensor w.length v tests
    have z : f = q := SchwartzMap.ext fun x => (hf x).trans (hq x).symm
    rw [expectation_eq,z]
    exact b.symm
  simp_rw [eq]
  exact P.characterContinuity _ _ _

theorem phase_continuity (P : Reconstruction.Phases T) (w : Word T) (t : ℝ) :
    Continuous fun i => reading (P.phaseTheory i).2 w t :=
  continuous_reading (T := T) P.phaseTheory (fun i => (P.source i).axioms)
    (fun i => (P.source i).translations) (fun i => (P.source i).commonAdjoint)
    (expectation_continuous P) w t

/-- The unconditioned three-sample estimate in physical time. Each word
is allowed its own arbitrarily late sequence of successful indices. -/
def PhaseEstimate (P : Reconstruction.Phases T) (τ : ℝ) : Prop :=
  ∀ w : Word T, CompactWord T w → WilsonMoments.Halves
    (WilsonMoments.average τ (mixture T.phaseMeasure P.phaseTheory w))

theorem selected_gap (h : T.Reconstructed) (P : Reconstruction.Phases T) {τ : ℝ}
    (ht : 0 < τ) (test : PhaseEstimate P τ) :
    Disjoint (operatorEnergies T) (Ioo 0 τ⁻¹) :=
  gap_from_mixture h P.phaseTheory (fun i => (P.source i).axioms) P.selectedTheory
    (phase_continuity P) ht test

theorem NovemberModel.phases (M : NovemberModel G) :
    Nonempty (Reconstruction.Phases M.hierarchy) := by
  obtain ⟨_,_,_,k⟩ := M.limit
  exact k.vacuumSectors

/-- The November realization supplies all the phase, vacuum and spectral
hypotheses. The estimate on the unconditioned correlations is open. -/
theorem november_from_estimate (construction : NovemberExistence)
    (estimate : ∀ G (M : NovemberModel G) (P : Reconstruction.Phases M.hierarchy),
      ∃ τ : ℝ, 0 < τ ∧ PhaseEstimate P τ) : NovemberTarget := by
  intro G
  obtain ⟨M,_⟩ := november_models construction G id strictMono_id
  obtain ⟨P⟩ := M.phases
  obtain ⟨τ,t,step⟩ := estimate G M P
  obtain ⟨a,b,c⟩ := M.spectrum_facts
  exact ⟨M,a,b,c,τ⁻¹,inv_pos.mpr t,selected_gap M.reconstructed P t step⟩

end

section
open Wilson

variable {T : Hierarchy C} {B : Maxwell.Reference g} {D : WilsonData B C}
  {p : ℕ → ℕ} {V : PeriodPointTable C}

theorem continuum_sampled (r : FixedPointReturns C V) (hp : StrictMono p)
    (h : ContinuumLimit D V p T) : Sampled T p := by
  intro n v x hx
  apply point_limit r hp v x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.pointwise n v {x} isCompact_singleton (singleton_subset_iff.mpr hx) ε hε]
    with k hk
  exact hk x (mem_singleton _)

theorem continuum_gap (r : FixedPointReturns C V) (hp : StrictMono p)
    (h : ContinuumLimit D V p T) {τ : ℝ} {ht : 0 < τ} (d : FiniteEstimate D p ht) :
    Disjoint (operatorEnergies T) (Ioo 0 (WilsonDyadic.rate τ)) := by
  obtain ⟨P⟩ := h.vacuumSectors
  exact gap_of_finite h.reconstruction P (continuum_sampled r hp h) h.phaseCorrelations d

variable {G : {g : GaugeGroup // g.IsSimple}}

def NovemberModel.indices (M : NovemberModel G) :=
  M.periods ∘ (M.run.refine M.periods M.increasing).indices

theorem NovemberModel.strict (M : NovemberModel G) : StrictMono M.indices :=
  M.increasing.comp (M.run.refine M.periods M.increasing).increasing

/-- The period selection and the finite insertions must match the same
realizing construction. Only one such choice per gauge group is needed. -/
def LatticeBound (M : NovemberModel G) : Prop :=
  ∃ (L : WilsonData M.free M.run.family) (U : PeriodPointTable M.run.family),
    FixedPointReturns M.run.family U ∧ ContinuumLimit L U M.indices M.hierarchy ∧
    ∃ (τ : ℝ) (ht : 0 < τ), FiniteEstimate L M.indices ht

theorem november_from_finite (bound : ∀ G, ∃ M : NovemberModel G, LatticeBound M) :
    NovemberTarget := by
  intro G
  obtain ⟨M,L,U,r,a,τ,ht,d⟩ := bound G
  obtain ⟨b,c,e⟩ := M.spectrum_facts
  exact ⟨M,b,c,e,WilsonDyadic.rate τ,WilsonDyadic.rate_pos ht,continuum_gap r M.strict a d⟩

/-- A sufficient estimate universal over Wilson data. The existence
theorem provides the trajectory, the reconstruction, the fixed-volume
limits and the refined sequence. -/
theorem november_uniform (construction : NovemberExistence)
    (bound : ∀ (g : GaugeGroup), g.IsSimple → ∀ {B : Maxwell.Reference g}
      {C : WilsonFamily g}, WilsonTrajectory B C → ∀ (D : WilsonData B C)
      (V : PeriodPointTable C) (p : ℕ → ℕ) (T : Hierarchy C), StrictMono p →
      FixedPointReturns C V → ContinuumLimit D V p T →
      ∃ (τ : ℝ) (ht : 0 < τ), FiniteEstimate D p ht) :
    NovemberTarget := by
  apply november_from_finite
  intro G
  obtain ⟨M,_⟩ := november_models construction G id strictMono_id
  obtain ⟨L,U,r,a⟩ := M.limit
  exact ⟨M,L,U,r,a,bound _ G.property M.realizes.1 L U M.indices M.hierarchy M.strict r a⟩

end

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.NovemberModel.nontrivial
#print axioms WilsonPublicCheck.NovemberModel.spectrum_facts
#print axioms WilsonPublicCheck.november_iff
#print axioms WilsonPublicCheck.november_from_estimate
#print axioms WilsonPublicCheck.continuum_gap
#print axioms WilsonPublicCheck.november_from_finite
#print axioms WilsonPublicCheck.november_uniform
