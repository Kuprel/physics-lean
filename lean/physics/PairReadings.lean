import physics.Axioms
import math.PairReadings
import physics.ExperimentalConditions
import physics.ComponentReadings
import physics.PulseCausality

namespace Theory
noncomputable section
open Filter Topology Asymptotics Axioms ExperimentalConditions TensorProduct PulseStatistics LocalPairs
  LabInterference ObserverSpectrum LaboratoryLimit LocalVacuum QuantumConsequences
  QuantumTheory QubitFromModel

variable {ι F H Frame Link : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} {φ : InteractingStatistics.Field ι F H n}
    {ops : F → F → Gates (H ⊗[ℂ] H)}
    {S : FieldLocality.Experiment Frame (F × F) Link}

namespace PairReadings

def controls (d : PulseComparisons φ ops) : Controls φ where
  ops := ops
  unitary := d.overlap
  couple i j f g := ⟨first_variation (quadratic_iff.mp (d.difference i j f g)),
    first_variation (quadratic_iff.mp (d.sum i j f g))⟩

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [AddCommGroup F] [Module ℂ F] {L : HistoryReadings.Lab A ι F}

omit [StarModule ℂ A] in
theorem separated {c : ℝ} (hc : 0 < c) (sites : E68 S L.support c) :
    PulseCausality.Separated S c (HistoryReadings.apart L) := by
  intro f a g b fg ab fb ag
  obtain ⟨i,empty|⟨p,hp,q,hq,margin⟩⟩ := sites f a g b
  · exact ⟨i,(mul_neg_of_pos_of_neg hc empty).trans_le (S.gap i _ _).coe_nonneg⟩
  refine ⟨i,sub_neg.mp (margin.trans_lt (sub_neg.mpr ?_))⟩
  rcases hp with hp|hp <;> rcases hq with hq|hq
  · exact fg p hp q hq
  · exact fb p hp q hq
  · exact ag p hp q hq
  · exact ab p hp q hq

variable {systems : ℕ → StateCount.System} {V G D : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Group D] {ρ : G →* (V →L[ℝ] V)}
    {X₀ : Set V} {M : Model ρ X₀ systems D} {O : Family systems}
    (rules : Rules M O)

def clock {K : FieldLocality.Controls (F × F) (H ⊗[ℂ] H)}
    (time : A21 S.dt) (record : FieldDetection S K) (speed : A22 S.dt S.dist) : ℝ :=
  (FieldLocality.spacelike_commutation S K time record speed).choose

omit [StarModule ℂ A] in
include rules in
/-- Use the very speed furnished by the causal experiment to calibrate
the time coordinate of the two-copy site measurements. -/
theorem causal_port (d : PulseComparisons φ ops)
    (sep : φ.sep = HistoryReadings.apart L) (time : A21 S.dt)
    (record : FieldDetection S (PulseCausality.paired φ (controls d)))
    (speed : A22 S.dt S.dist)
    (sites : E68 S L.support (clock time record speed)) :
    PulseCausality.Separated S (clock time record speed) φ.sep ∧
      ∃ port : Port (O 2), no_disturbance φ (controls d) port := by
  obtain ⟨port⟩ := exists_port rules
  have bound := (FieldLocality.spacelike_commutation S _ time record speed).choose_spec
  have cut : PulseCausality.Separated S (clock time record speed) φ.sep := by
    rw [sep]; exact separated bound.1 sites
  refine ⟨cut,port,?_⟩
  intro f a g b fg ab fb ag U hu V hv x hx z hz r hr t ht er et
  have loc := bound.2.2 (f,a) (g,b) (cut f a g b fg ab fb ag)
  rw [frequency port ht et,frequency port hr er]
  exact loc.fringe U hu V hv x hx z hz

open ComponentReadings
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : State A} (w : HistoryReadings.Presentation L) (T : Translates z (HistoryReadings.histories w))
    {P : ComponentReadings.Panel ι F E n} (d : ComponentMeasurements L z P)
    {J : Type*} {s : J → Set ℝ} {vac : ℝ} {prep : ι → ℝ → ℕ → ℝ → Prop}
    (spectrumBound : A24 s)
    (copies : ∀ i, A25 s vac (ObserverReadings.windows (P.μ i)) (prep i))
    {gates : F → F → Gates (z.Domain ⊗[ℂ] z.Domain)}

local notation "B₀" => HistoryReadings.histories w
local notation "C₀" => components w d spectrumBound copies
local notation "M₀" => multiplet z B₀ T C₀
local notation "Φ₀" => field M₀

include rules in
/-- The controls on the measured field have the two required first
variations. The same field carries spatial translations that fix its
vacuum. A single clock is used to locate and test all joint gates. -/
theorem paired_field_access
    (pulses : PulseComparisons Φ₀ gates)
    (time : A21 S.dt) (record : FieldDetection S (PulseCausality.paired Φ₀ (controls pulses)))
    (speed : A22 S.dt S.dist) (sites : E68 S L.support (clock time record speed)) :
    PulseCausality.Separated S (clock time record speed) (HistoryReadings.apart L) ∧
    ∃ K : Controls Φ₀, K.ops = gates ∧
    ∃ tr : LocalPairs.Translations Φ₀, (∀ k, tr.act k z.vacuum = z.vacuum) ∧
    ∃ port : Port (O 2), no_disturbance Φ₀ K port := by
  obtain ⟨cut,port,nd⟩ := causal_port rules (L := L) pulses rfl time record speed sites
  exact ⟨cut,controls pulses,rfl,translations z B₀ T C₀,
    fun k => vacuum_motion w T ((k:ℝ)/2) (-(k:ℝ)/2),port,nd⟩

include rules in
theorem exchange {i} (test : SpacelikeProbes L z P i)
    (pulses : PulseComparisons Φ₀ gates)
    (time : A21 S.dt) (record : FieldDetection S (PulseCausality.paired Φ₀ (controls pulses)))
    (speed : A22 S.dt S.dist) (sites : E68 S L.support (clock time record speed)) :
    ∀ j k f g, HistoryReadings.apart L f g →
      (Even n → X z B₀ j f * X z B₀ k g = X z B₀ k g * X z B₀ j f) ∧
      (Odd n → X z B₀ j f * X z B₀ k g = -(X z B₀ k g * X z B₀ j f)) := by
  obtain ⟨inv,up,down,_⟩ := interacting_field_model d spectrumBound copies w T
  obtain ⟨v,nz,h⟩ := spacelike_field_tests w T d spectrumBound copies test
  obtain ⟨_,K,_,tr,_,port,nd⟩ :=
    paired_field_access rules w T d spectrumBound copies pulses time record speed sites
  exact PulseStatistics.general_spin_statistics port M₀ K tr nd inv up down ⟨i,v,nz,h⟩

section FromLaboratory
variable {R : HistoryReadings.Panel systems A} (r : HistoryReadings.Represented O R)
  (h : E40 (LaboratoryLimit.average rules (HistoryReadings.samples r)))
  (shifts : A20 (HistoryReadings.shiftLimit L (LaboratoryLimit.average rules (HistoryReadings.samples r))))
  {values : Set ℝ} {run : ℝ → ℕ → ℝ → Prop}
  (repeatClock : A25 s vac values run)

/-- The state used for all three scans of the reconstructed laboratory. -/
abbrev prepared := LaboratoryLimit.limit rules (HistoryReadings.samples r)
  (HistoryReadings.convergent_laboratory_data rules r h).1

variable (clocks : HistoryReadings.Clocks L values (prepared rules r h))
  (scan₁ : ComponentMeasurements L (prepared rules r h) P)
  {pulses₁ : F → F → Gates ((prepared rules r h).Domain ⊗[ℂ] (prepared rules r h).Domain)}

local notation "Z₁" => prepared rules r h
local notation "T₁" =>
  And.left (HistoryReadings.reconstruct rules r w spectrumBound repeatClock h shifts clocks)
local notation "source₁" => field (multiplet Z₁ B₀ T₁ (components w scan₁ spectrumBound copies))

/-- Perform all three scans on the state reconstructed from the given
finite histories. No vacuum or translation law is supplied separately. -/
theorem exchange_from_readings {i} (test : SpacelikeProbes L Z₁ P i)
    (pulses : PulseComparisons source₁ pulses₁)
    (time : A21 S.dt) (record : FieldDetection S (PulseCausality.paired source₁ (controls pulses)))
    (speed : A22 S.dt S.dist) (sites : E68 S L.support (clock time record speed)) :
    ∀ j k f g, HistoryReadings.apart L f g →
      (Even n → X Z₁ B₀ j f * X Z₁ B₀ k g = X Z₁ B₀ k g * X Z₁ B₀ j f) ∧
      (Odd n → X Z₁ B₀ j f * X Z₁ B₀ k g = -(X Z₁ B₀ k g * X Z₁ B₀ j f)) :=
  exchange rules w T₁ scan₁ spectrumBound copies test pulses time record speed sites
end FromLaboratory
end PairReadings
end
end Theory
