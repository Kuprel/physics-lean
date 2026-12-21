import checks.CheckTraceAxis
import math.MassEnergyEdge

/-!
# The threshold in the trace and the physical spectrum

Given the mass representation, any physical energy gap excludes
strictly lighter contributions. Positive weight at its endpoint forces
the endpoint to be a spectral value by closedness, even when no
normalizable eigenvector is present there.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open MassProfile
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
  {ρ : Measure ℝ} {m η : ℝ}

theorem none_below (a : Represents M.tracePair ρ)
    (d : Disjoint M.spectrum (Ioo 0 m)) : ρ (Iio m) = 0 := by
  apply a.edge (C := Real.exp m * M.tracePair 1)
  apply Frequently.of_forall
  intro n
  have q : 1 ≤ (n+1:ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg _)
  apply (trace_decay M d zero_lt_one q).trans
  rw [← mul_assoc,← Real.exp_add,show -m * ((n:ℝ) + 1 - 1) = -m * (n+1:ℝ) + m by ring]

theorem limit_weight (a : Represents M.tracePair ρ) (p : 0 < m)
    (d : Disjoint M.spectrum (Ioo 0 m)) :
    Tendsto (fun n : ℕ => M.tracePair (n+1:ℝ) / MassProfile.kernel (n+1:ℝ) m)
      atTop (𝓝 (ρ.real {m})) :=
  (MassProfile.limit a.finite (none_below M a d) p).congr (a.ratio_eq p)

theorem vacuum_window (l : IsLeast (M.spectrum ∩ Ioi 0) m) :
    Disjoint M.spectrum (Ioo 0 m) :=
  Set.disjoint_left.mpr fun _ h b => b.2.not_ge (l.2 ⟨h,b.1⟩)

theorem endpoint (a : Represents M.tracePair ρ) (p : 0 < m)
    (d : Disjoint M.spectrum (Ioo 0 m)) (w : 0 < ρ {m}) :
    IsLeast (M.spectrum ∩ Ioi 0) m := by
  have c : IsClosed M.spectrum := by
    change IsClosed (operatorEnergies M.hierarchy)
    rw [generator_spectrum M.properties.1]
    exact energies_closed _
  have k : m ∈ M.spectrum := by
    by_contra v
    obtain ⟨ε,e,b⟩ := Metric.isOpen_iff.mp c.isOpen_compl m v
    have q : Disjoint M.spectrum (Ioo 0 (m+ε)) := by
      apply Set.disjoint_left.mpr
      intro x hx h
      rcases lt_or_ge x m with h'|h'
      · exact Set.disjoint_left.mp d hx ⟨h.1,h'⟩
      have z : x ∈ Metric.ball m ε := by
        rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h')]
        linarith [h.2]
      exact b z hx
    exact w.ne' (measure_mono_null (singleton_subset_iff.mpr
      (mem_Iio.mpr (lt_add_of_pos_right m e))) (none_below M a q))
  exact ⟨⟨k,p⟩,fun _ h => le_of_not_gt fun l => Set.disjoint_left.mp d h.1 ⟨h.2,l⟩⟩

theorem criterion (ρ : MatchedModel G → Measure ℝ)
    (a : ∀ M, Represents M.tracePair (ρ M)) :
    UnsolvedTargets.lightestScalarGlueball (fun M => M.spectrum) ρ ↔
      ∃ M : MatchedModel G, ∃ m η : ℝ, 0 < m ∧ 0 < η ∧
        Disjoint M.spectrum (Ioo 0 m) ∧ MassProfile.test M.tracePair m η := by
  rw [MatchedModel.trace_criterion ρ a]
  constructor
  · rintro ⟨N,x,y,p,e,l,w⟩
    exact ⟨N,x,y,p,e,vacuum_window N l,w⟩
  rintro ⟨N,x,y,p,e,d,w⟩
  exact ⟨N,x,y,p,e,endpoint N (a N) p d ((test_iff (a N) p e).mpr w).1,w⟩

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.none_below
#print axioms WilsonPublicCheck.Trace.limit_weight
#print axioms WilsonPublicCheck.Trace.vacuum_window
#print axioms WilsonPublicCheck.Trace.endpoint
#print axioms WilsonPublicCheck.Trace.criterion
