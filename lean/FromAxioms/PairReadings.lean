import FromAxioms.ComponentReadings
import FromAxioms.PulseCausality

/-!
# Paired controls from the two quadratures of a local pulse

The calibration tests finite pulse strengths on the common domain.
There is no differentiability hypothesis on these controls. A20 applies
to a change of a binary probability and A21 bounds the common speed.
-/
namespace FromAxioms
noncomputable section
open Filter Topology Asymptotics SourceNode TensorProduct PulseStatistics LocalPairs
  LabInterference ObserverSpectrum LaboratoryLimit LocalVacuum QuantumConsequences
  QuantumTheory QubitFromModel

namespace PairReadings
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The two readings are the real and imaginary parts of the interference
residual with the no-pulse fringe subtracted. -/
def scan (S : Gates E) (B : Module.End ℂ E) : Prop :=
  ∃ U : ℝ → E ≃ₗ[ℂ] E, (∀ t, U t ∈ S) ∧ U 0 = LinearEquiv.refl ℂ E ∧
  ∀ x y, ∃ C : ℝ, ∀ᶠ t in 𝓝 (0:ℝ),
    let r := inner ℂ x (U t y) - inner ℂ x y - t • inner ℂ x (B y)
    |r.re| ≤ C * t^2 ∧ |r.im| ≤ C * t^2

theorem first_variation {S : Gates E} {B : Module.End ℂ E} (h : scan S B) : pulse S B := by
  obtain ⟨U,mem,id,read⟩ := h
  refine ⟨U,mem,id,fun x y => ?_⟩
  obtain ⟨C,bound⟩ := read x y
  rw [hasDerivAt_iff_isLittleO]
  simp only [sub_zero,id,LinearEquiv.refl_apply]
  apply IsBigO.trans_isLittleO _ (isLittleO_pow_id (by decide : 1 < 2))
  refine isBigO_iff.mpr ⟨C+C,?_⟩
  filter_upwards [bound] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg t),add_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ht.1 ht.2)
end PairReadings

variable {ι F H Frame Link : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} {φ : InteractingStatistics.Field ι F H n}
    {ops : F → F → Gates (H ⊗[ℂ] H)}
    {S : FieldLocality.Experiment Frame (F × F) Link}

structure SourceNode.A19.pairedPulses (φ : InteractingStatistics.Field ι F H n)
    (ops : F → F → Gates (H ⊗[ℂ] H)) : Prop where
  overlap : ∀ f g, ∀ U ∈ ops f g, ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y
  scans : ∀ i j f g,
    let A := pair φ i j f g
    let B := pair φ (φ.adj i) (φ.adj j) (φ.conj f) (φ.conj g)
    PairReadings.scan (ops f g) (A-B) ∧ PairReadings.scan (ops f g) (Complex.I • (A+B))

/-- Sites for a joint pulse stay inside the union of its two measured
supports. Coordinates express time as a length at the common speed.
An empty time window is allowed for an inactive port. -/
def SourceNode.A19.pairedSites (S : FieldLocality.Experiment Frame (F × F) Link)
    (supp : F → Set (ℝ × ℝ)) (c : ℝ) : Prop :=
  ∀ f a g b, ∃ i, S.elapsed i (f,a) (g,b) < 0 ∨
    ∃ p ∈ supp f ∪ supp a, ∃ q ∈ supp g ∪ supp b,
      c * S.elapsed i (f,a) (g,b) ≤ |p.1 - q.1| ∧ |p.2 - q.2| ≤ (S.gap i (f,a) (g,b) : ℝ)

namespace PairReadings

def controls (d : A19.pairedPulses φ ops) : Controls φ where
  ops := ops
  unitary := d.overlap
  couple i j f g := ⟨first_variation (d.scans i j f g).1,first_variation (d.scans i j f g).2⟩

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [AddCommGroup F] [Module ℂ F] {L : HistoryReadings.Lab A ι F}

omit [StarModule ℂ A] in
theorem separated {c : ℝ} (hc : 0 < c) (sites : A19.pairedSites S L.support c) :
    PulseCausality.Separated S c (HistoryReadings.apart L) := by
  intro f a g b fg ab fb ag
  obtain ⟨i,empty|⟨p,hp,q,hq,ht,hx⟩⟩ := sites f a g b
  · exact ⟨i,(mul_neg_of_pos_of_neg hc empty).trans_le (S.gap i _ _).coe_nonneg⟩
  refine ⟨i,lt_of_le_of_lt ht (lt_of_lt_of_le ?_ hx)⟩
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
    (time : A20 S.dt) (record : A20.field S K) (speed : A21 S.dt S.dist) : ℝ :=
  (FieldLocality.spacelike_commutation S K time record speed).choose

include rules in
/-- Use the very speed furnished by the causal experiment to calibrate
the time coordinate of the two-copy site measurements. -/
theorem causal_port (d : A19.pairedPulses φ ops)
    (sep : φ.sep = HistoryReadings.apart L) (time : A20 S.dt)
    (record : A20.field S (PulseCausality.paired φ (controls d)))
    (speed : A21 S.dt S.dist)
    (sites : A19.pairedSites S L.support (clock time record speed)) :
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
    {z : State A} (w : A19.historyWords L) (T : Translates z (HistoryReadings.histories w))
    {P : ComponentReadings.Panel ι F E n} (d : A19.componentScan L z P)
    {J : Type*} {s : J → Set ℝ} {vac : ℝ} {prep : ι → ℝ → ℕ → ℝ → Prop}
    (a22 : A22 s)
    (copies : ∀ i, A22.repeatable s vac (ObserverReadings.windows (P.μ i)) (prep i))
    {gates : F → F → Gates (z.Domain ⊗[ℂ] z.Domain)}

local notation "B₀" => HistoryReadings.histories w
local notation "C₀" => components w d a22 copies
local notation "M₀" => multiplet z B₀ T C₀
local notation "Φ₀" => field M₀

include rules in
/-- The controls on the measured field have the two required first
variations. The same field carries spatial translations that fix its
vacuum. A single clock is used to locate and test all joint gates. -/
theorem paired_field_access
    (pulses : A19.pairedPulses Φ₀ gates)
    (time : A20 S.dt) (record : A20.field S (PulseCausality.paired Φ₀ (controls pulses)))
    (speed : A21 S.dt S.dist) (sites : A19.pairedSites S L.support (clock time record speed)) :
    PulseCausality.Separated S (clock time record speed) (HistoryReadings.apart L) ∧
    ∃ K : Controls Φ₀, K.ops = gates ∧
    ∃ tr : LocalPairs.Translations Φ₀, (∀ k, tr.act k z.vacuum = z.vacuum) ∧
    ∃ port : Port (O 2), no_disturbance Φ₀ K port := by
  obtain ⟨cut,port,nd⟩ := causal_port rules (L := L) pulses rfl time record speed sites
  exact ⟨cut,controls pulses,rfl,translations z B₀ T C₀,
    fun k => vacuum_motion w T ((k:ℝ)/2) (-(k:ℝ)/2),port,nd⟩

include rules in
theorem exchange {i} (test : A19.spacelikeScan L z P i)
    (pulses : A19.pairedPulses Φ₀ gates)
    (time : A20 S.dt) (record : A20.field S (PulseCausality.paired Φ₀ (controls pulses)))
    (speed : A21 S.dt S.dist) (sites : A19.pairedSites S L.support (clock time record speed)) :
    ∀ j k f g, HistoryReadings.apart L f g →
      (Even n → X z B₀ j f * X z B₀ k g = X z B₀ k g * X z B₀ j f) ∧
      (Odd n → X z B₀ j f * X z B₀ k g = -(X z B₀ k g * X z B₀ j f)) := by
  obtain ⟨inv,up,down,_⟩ := interacting_field_model d a22 copies w T
  obtain ⟨v,nz,h⟩ := spacelike_field_tests w T d a22 copies test
  obtain ⟨_,K,_,tr,_,port,nd⟩ :=
    paired_field_access rules w T d a22 copies pulses time record speed sites
  exact PulseStatistics.general_spin_statistics port M₀ K tr nd inv up down ⟨i,v,nz,h⟩

section FromLaboratory
variable {R : HistoryReadings.Panel systems A} (r : A19.resolutions O R)
  (h : A19.refinement rules r) (shifts : A19.shiftComparison rules r L)
  {values : Set ℝ} {run : ℝ → ℕ → ℝ → Prop}
  (repeatClock : A22.repeatable s vac values run)

/-- The state used for all three scans of the reconstructed laboratory. -/
abbrev prepared := LaboratoryLimit.limit rules (HistoryReadings.samples r)
  (HistoryReadings.convergent_laboratory_data rules r h).1

variable (clocks : HistoryReadings.Clocks L values (prepared rules r h))
  (scan₁ : A19.componentScan L (prepared rules r h) P)
  {pulses₁ : F → F → Gates ((prepared rules r h).Domain ⊗[ℂ] (prepared rules r h).Domain)}

local notation "Z₁" => prepared rules r h
local notation "T₁" =>
  And.left (HistoryReadings.reconstruct rules r w a22 repeatClock h shifts clocks)
local notation "source₁" => field (multiplet Z₁ B₀ T₁ (components w scan₁ a22 copies))

/-- Perform all three scans on the state reconstructed from the given
finite histories. No vacuum or translation law is supplied separately. -/
theorem exchange_from_readings {i} (test : A19.spacelikeScan L Z₁ P i)
    (pulses : A19.pairedPulses source₁ pulses₁)
    (time : A20 S.dt) (record : A20.field S (PulseCausality.paired source₁ (controls pulses)))
    (speed : A21 S.dt S.dist) (sites : A19.pairedSites S L.support (clock time record speed)) :
    ∀ j k f g, HistoryReadings.apart L f g →
      (Even n → X Z₁ B₀ j f * X Z₁ B₀ k g = X Z₁ B₀ k g * X Z₁ B₀ j f) ∧
      (Odd n → X Z₁ B₀ j f * X Z₁ B₀ k g = -(X Z₁ B₀ k g * X Z₁ B₀ j f)) :=
  exchange rules w T₁ scan₁ a22 copies test pulses time record speed sites

end FromLaboratory
end PairReadings
end
end FromAxioms
