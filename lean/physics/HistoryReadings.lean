import physics.Axioms
import math.HistoryReadings
import physics.ExperimentalConditions
import physics.LaboratoryCluster
import physics.LaboratorySpectra
import physics.ObserverReadings

namespace Theory
noncomputable section
open Filter Topology MeasureTheory Axioms ExperimentalConditions LaboratoryLimit LocalVacuum
  QubitFromModel QuantumConsequences QuantumTheory HistoryStatistics

variable {A ι F : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  [AddCommGroup F] [Module ℂ F]
  {systems : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
  {S : Set V} {M : Model ρ S systems H} {ops : Family systems}

open HistoryReadings

variable (rules : Rules M ops) {P : Panel systems A}
  {L : Lab A ι F} (r : Represented ops P) (w : Presentation L)

namespace HistoryReadings
variable {J : Type*} {s : J → Set ℝ} {vac : ℝ} {prep : ℝ → ℕ → ℝ → Prop}
  {readings : Set ℝ} (stable : A26 s) (copies : A27 s vac readings prep)

omit [Ring A] [StarRing A] [Algebra ℂ A] in
theorem refinement_of_summable {read : A → ℕ → ℂ} {e : A → ℕ → ℝ}
    (total : ∀ a, Summable (e a))
    (step : ∀ a k, dist (read a k) (read a (k+1)) ≤ e a k) : E40 read :=
  fun a => cauchySeq_of_summable_dist ((summable_steps_iff read).mp ⟨e,total,step⟩ a)

omit [Ring A] [StarRing A] [Algebra ℂ A] in
theorem refinement_of_geometric {read : A → ℕ → ℂ} {C r : A → ℝ}
    (hr : ∀ a, 0 ≤ r a) (lt : ∀ a, r a < 1)
    (step : ∀ a k, dist (read a k) (read a (k+1)) ≤ C a * r a ^ k) :
    E40 read :=
  fun a => cauchy_of_geometric (hr a) (lt a) (step a)

/-- Compare the reference readings of the same translated experiment. -/
theorem comparison_iff {mean : A → ℂ} :
    A22 (shiftReadout L mean) ↔ ∀ t u a, mean (L.move t u a) = mean a :=
  shift_iff

/-- For convergent readings it suffices to compare the limiting
experiment. No agreement at any finite resolution is required. -/
theorem shifts_iff {read : A → ℕ → ℂ}
    (conv : ∀ a, ∃ z, Tendsto (read a) atTop (𝓝 z)) :
    A22 (shiftLimit L read) ↔ ∀ t u a, Tendsto
      (fun k => read (L.move t u a) k - read a k) atTop (𝓝 0) :=
  limit_iff conv

theorem shifts_of_comparison {read : A → ℕ → ℂ}
    (h : ∀ k, A22 (shiftReadout L (fun a => read a k))) :
    A22 (shiftLimit L read) := by
  apply comparison_iff.mpr
  intro t u a
  rw [show read (L.move t u a) = read a from
    funext fun k => comparison_iff.mp (h k) t u a]

theorem convergent_laboratory_data (h : E40 (LaboratoryLimit.average rules (HistoryReadings.samples r))) :
    converges rules (samples r) ∧ ∀ k, matrix rules (samples r) k ∈
      StateAutomorphisms.densities (Fin (P.size k+1)) := by
  exact ⟨fun a => cauchySeq_tendsto_of_complete (h a),physical rules (samples r)⟩

theorem uniform (conv : converges rules (samples r))
    (shifts : A22 (shiftLimit L (average rules (samples r)))) :
    LaboratoryCluster.uniform rules (samples r) (histories w) :=
  (shifts_iff conv).mp shifts

include stable copies in
theorem resolution {f : ℝ → ℂ} (scan : FrequencyWindows readings f) : resolved f := by
  obtain ⟨μ,u,hp,windows,limit⟩ := scan
  obtain ⟨w,hi,hw,form⟩ := weight_of_bands hp limit
  exact ⟨μ,w,hi,hw,fun K hk fin => ObserverReadings.nonnegative stable copies _ (windows K hk fin),form⟩

variable [StarModule ℂ A]

structure Clocks (L : Lab A ι F) (readings : Set ℝ) (z : State A) : Prop where
  first : ∀ (v : z.model.F) a u, FrequencyWindows readings
    (fun t => inner ℂ v (z.model.j (L.move t u a)))
  second : ∀ (v : z.model.F) a t, FrequencyWindows readings
    (fun u => inner ℂ v (z.model.j (L.move t u a)))

include stable copies in
theorem history_translation_spectra (shifts : A22 (HistoryReadings.shiftLimit L (LaboratoryLimit.average rules (HistoryReadings.samples r))))
    (conv : converges rules (samples r))
    (clocks : Clocks L readings (LaboratoryLimit.limit rules (samples r) conv)) :
    Frames rules (samples r) conv (histories w) :=
  ⟨uniform rules r w conv shifts,fun v a u => resolution stable copies (clocks.first v a u),
    fun v a t => resolution stable copies (clocks.second v a t)⟩

include stable copies in
/-- The state is the specified limit of the finite readings. This form
allows later experiments on that same state, with no choice of vacuum. -/
theorem reconstruct (h : E40 (LaboratoryLimit.average rules (HistoryReadings.samples r))) (shifts : A22 (HistoryReadings.shiftLimit L (LaboratoryLimit.average rules (HistoryReadings.samples r))))
    (clocks : Clocks L readings (LaboratoryLimit.limit rules (samples r)
      (convergent_laboratory_data rules r h).1)) :
    let z := LaboratoryLimit.limit rules (samples r) (convergent_laboratory_data rules r h).1
    Translates z (histories w) ∧
      InteractingStatistics.cyclic (fun i => X z (histories w) i) (apart L) z.vacuum := by
  let conv := (convergent_laboratory_data rules r h).1
  have T := translates rules (samples r) conv (histories w)
    (history_translation_spectra rules r w stable copies shifts conv clocks)
  exact ⟨T,cyclicity _ _ T⟩

include stable copies in
theorem vacuum (h : E40 (LaboratoryLimit.average rules (HistoryReadings.samples r))) (shifts : A22 (HistoryReadings.shiftLimit L (LaboratoryLimit.average rules (HistoryReadings.samples r))))
    (clocks : ∀ conv, Clocks L readings (LaboratoryLimit.limit rules (samples r) conv)) :
    ∃ z : State A, (∀ a, Tendsto (average rules (samples r) a) atTop (𝓝 (z.mean a))) ∧
      Translates z (histories w) ∧
      InteractingStatistics.cyclic (fun i => X z (histories w) i) (apart L) z.vacuum := by
  have conv := (convergent_laboratory_data rules r h).1
  let z := LaboratoryLimit.limit rules (samples r) conv
  exact ⟨z,moments rules (samples r) conv,
    reconstruct rules r w stable copies h shifts (clocks conv)⟩

section Bounded
variable {D : Type*} [CStarAlgebra D]

/-- Cluster points need not be unique. Vanishing finite discrepancies
are enough to supply the comparison at every approximable state. -/
theorem cluster_comparison {Q : Panel systems D} {B : Lab D ι F}
    (q : Represented ops Q) (b : Presentation B)
    (hu : LaboratoryCluster.uniform rules (samples q) (histories b))
    (z : State D) (hz : LaboratoryCluster.approximable rules (samples q) z) :
    A22 (shiftReadout B z.mean) :=
  comparison_iff.mpr (LaboratoryCluster.stationary rules (samples q) (histories b) z hz hu)

include stable copies in
theorem cluster {Q : Panel systems D} {B : Lab D ι F}
    (q : Represented ops Q) (b : Presentation B)
    (shifts : ∀ z, LaboratoryCluster.approximable rules (samples q) z →
      A22 (shiftReadout B z.mean))
    (clocks : ∀ z, LaboratoryCluster.approximable rules (samples q) z → Clocks B readings z) :
    ∃ z : State D, LaboratoryCluster.approximable rules (samples q) z ∧
      Translates z (histories b) := by
  obtain ⟨z,hz⟩ := LaboratoryCluster.experiments generated rules (samples q)
  have h := clocks z hz
  have windows : EnergyWindows (histories b) z :=
    ⟨fun v a u => resolution stable copies (h.first v a u),
      fun v a t => resolution stable copies (h.second v a t)⟩
  exact ⟨z,hz,windows.translates _ (comparison_iff.mp (shifts z hz))⟩
end Bounded
end HistoryReadings
end
end Theory
