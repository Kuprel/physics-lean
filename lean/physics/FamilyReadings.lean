import math.FamilyReadings
import physics.ExperimentalConditions

namespace Theory
noncomputable section
open Charges ChiralCharges ExperimentalConditions

open FamilyReadings

namespace ExperimentalConditions.FamilyScan
variable {l : List Kind}

theorem toMeasurements (h : FamilyScan l) : Measurements l :=
  ⟨fun k hk => ⟨h.colours k hk,h.partners k hk,h.hand k hk⟩,
    h.bound,h.weak,h.total,h.uncoloured,h.flips⟩

theorem of_measurements (m : Measurements l) (h : Minimal l) : FamilyScan l :=
  ⟨fun k hk => (m.valid k hk).1,fun k hk => (m.valid k hk).2.1,
    fun k hk => (m.valid k hk).2.2,m.bound,m.weak,m.total,m.uncoloured,m.flips,h⟩

end ExperimentalConditions.FamilyScan

namespace FamilyReadings

variable {l : List Kind}

/-- Apply the finite classification to a measured family. -/
theorem fermion_family (h : FamilyScan l) :
    ∃ q e : ℝ, l.Perm (family q e) :=
  classify h.toMeasurements h.minimal

/-- Quantization now applies to the measured population in its original order. -/
theorem quantization (h : FamilyScan l) (hc : Consistent l) :
    l.Perm (family (2/3) (-1)) := by
  obtain ⟨q,e,p⟩ := fermion_family h
  obtain ⟨rfl,rfl⟩ := (charges_forced q e).mp ((consistent_perm p).mp hc)
  exact p

/-- The diagonal tests and the four anomaly sums agree on this population. -/
theorem traces (h : FamilyScan l) : AnomalyTraces.Cancel l ↔ Consistent l := by
  obtain ⟨q,e,p⟩ := fermion_family h
  have ha : AnomalyTraces.Allowed l := by
    intro k hk
    have mem := p.mem_iff.mp hk
    simp [family] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> simp
  have base (a b u : ℝ) : AnomalyTraces.anomaly l a b u 0 0 = 0 := by
    unfold AnomalyTraces.anomaly
    rw [(p.map _).sum_eq]
    norm_num [family, AnomalyTraces.weights]
    ring
  rw [AnomalyTraces.cancel_iff l ha, and_iff_right base]

open PolarizationRates

/-- The separate two-probe hypotheses are still required. Their inputs
can now be copies of the original measured list of multiplets. -/
theorem measured_cancellation (h : FamilyScan l) (A B : ArrayProbe)
    {m : ℕ} (hm : 0 < m) (ha : unchanged A (ChargeTests.copies m l) 0)
    (hb : unchanged B (ChargeTests.copies m l) 1) :
    Consistent l := by
  obtain ⟨q,e,p⟩ := fermion_family h
  have sums := (PolarizationRates.charges A B hm
    ((probe_perm p A m 0).mp ha) ((probe_perm p B m 1).mp hb)).1
  exact (consistent_perm p).mpr sums

/-- With both probe readings, quantization is a statement about the
measured list, including its handedness and colour multiplicities. -/
theorem measured_charges (h : FamilyScan l) (A B : ArrayProbe)
    {m : ℕ} (hm : 0 < m) (ha : unchanged A (ChargeTests.copies m l) 0)
    (hb : unchanged B (ChargeTests.copies m l) 1) :
    l.Perm (family (2/3) (-1)) :=
  quantization h (measured_cancellation h A B hm ha hb)

theorem family_test (q e : ℝ) : FamilyScan (family q e) :=
  FamilyScan.of_measurements (family_scan q e).1 (family_scan q e).2

theorem family_test_iff : FamilyScan l ↔ ∃ q e : ℝ, l.Perm (family q e) :=
  ⟨fermion_family,fun h => let p := (classification_iff.mp h); FamilyScan.of_measurements p.1 p.2⟩
end FamilyReadings
end
end Theory
