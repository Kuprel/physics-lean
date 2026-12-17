import FromAxioms.AdSReadings
import FromAxioms.AdSSymmetry

/-! # Stress reconstruction and classical variation on the transmitted profiles -/
namespace FromAxioms.BoundaryTransport
noncomputable section
open AdSBoundary AdSGravity SourceNode RecordSignals AdSSymmetry
open BTZ (radius reciprocal)
open Holography (brownHenneaux)

variable {I X : Type*} {R : Experiment I X ℝ} {L : ℝ}

/-- Read the two stress combinations at the two attainable endpoints.
The spatial coordinate in the Bondi chart uses the clock unit. -/
def Signals (R : Experiment I X ℝ) (F : Profile × Profile) (i : I) (z : X)
    (r u : ℝ) (s : AdSReadings.Coeff) : Prop :=
  let c := R.limit
  let x := (R.chart i z).1
  let t := (R.chart i z).2
  ∃ l m, R.can i z l ∧ R.can i z m ∧
    R.chart i l = (x-c*u,t+u) ∧ R.chart i m = (x+c*u,t+u) ∧
    value (s.1 + s.2) ![t+u,r,(R.chart i l).1/c] = F.1.val (t+x/c) ∧
    value (s.1 - s.2) ![t+u,r,(R.chart i m).1/c] = F.2.val (t-x/c)

variable (records : A19.records R) (fwd : A20 R.elapsed)
    (bound : A21 R.elapsed R.distance) (trials : A21.trials R)
    (hL : 0 < L) (F : Profile × Profile) (i : I) (z : X) (r u : ℝ) (hu : 0 < u)
include records fwd bound trials hL hu

/-- Uniqueness is within the specified flat Bondi gauge. -/
theorem metric :
    ∃ s : Solutions L, readout s.val = F ∧ Signals R F i z r u s.val ∧
      ∀ g, AdSStress.Admissible L g ∧ AdSStress.HasStress L g (AdSStress.stress s.val) ↔
        g = bulk radius s.val.1 s.val.2 L := by
  obtain ⟨s,⟨sol,rd,sig⟩,_⟩ := AdSReadings.boundary records fwd bound trials hL F i z r u hu
  let t : Solutions L := ⟨s,sol⟩
  refine ⟨t,rd,sig,fun g => ?_⟩
  have ok : AdSStress.Admissible L (bulk radius s.1 s.2 L) ∧
      AdSStress.HasStress L (bulk radius s.1 s.2 L) (AdSStress.stress s) :=
    ⟨⟨t,rfl⟩,(AdSStress.has_stress_iff hL.ne' t _).mpr rfl⟩
  exact ⟨fun hg => (AdSStress.unique_metric hL.ne' ok.2.1).unique hg ok,
    fun eq => eq.symm ▸ ok⟩

/-- Vary the very metric picked by those stress limits. The scale of
the stress is fixed by the classical BTZ normalization. -/
theorem central (G : ℝ) :
    ∃ s : Solutions L, readout s.val = F ∧ Signals R F i z r u s.val ∧
      ∀ g, AdSStress.Admissible L g → AdSStress.HasStress L g (AdSStress.stress s.val) →
      ∀ f Y : Field, Conformal D f Y →
      let P := s.val.1
      let Q := s.val.2
      let dg := lie D (vector D reciprocal Q f Y) g
      (1 / (16 * L * G) : ℝ) • (dg 0 0 + 2 * dg 0 2) =
          ward (brownHenneaux L G) (f + Y) ((L / (4 * G)) • (P + Q)) ∧
      (1 / (16 * L * G) : ℝ) • (dg 0 0 - 2 * dg 0 2) =
          ward (brownHenneaux L G) (f - Y) ((L / (4 * G)) • (P - Q)) := by
  obtain ⟨s,rd,sig,unique⟩ := metric records fwd bound trials hL F i z r u hu
  refine ⟨s,rd,sig,?_⟩
  intro g hg ht f Y hf
  rw [(unique g).mp ⟨hg,ht⟩]
  exact bulk_to_ward hL.ne' G s f Y hf

/-- Even on this one solution a cubic conformal change distinguishes
the coefficient of the third derivative. -/
theorem unique_charge (G : ℝ) :
    ∃ s : Solutions L, readout s.val = F ∧ Signals R F i z r u s.val ∧
      ∀ c : ℝ, (∀ f Y : Field, Conformal D f Y →
        let P := s.val.1
        let Q := s.val.2
        let dg := lie D (vector D reciprocal Q f Y) (bulk radius P Q L)
        (1 / (16 * L * G) : ℝ) • (dg 0 0 + 2 * dg 0 2) =
          ward c (f + Y) ((L / (4 * G)) • (P + Q))) ↔ c = brownHenneaux L G := by
  obtain ⟨s,rd,sig,law⟩ := central records fwd bound trials hL F i z r u hu G
  have actual := law _ ⟨s,rfl⟩ ((AdSStress.has_stress_iff hL.ne' s _).mpr rfl)
  refine ⟨s,rd,sig,fun c => ⟨fun h => ?_,fun hc f Y hf => hc.symm ▸ (actual f Y hf).1⟩⟩
  let X := nullCoord ^ 3
  have hx : D 2 X = D 0 X := by simpa only [one_smul] using cubic_chiral.2
  have ch : Conformal D X X := ⟨cubic_chiral.1,cubic_chiral.1,hx.symm,hx.symm⟩
  have eq := (h X X ch).symm.trans (actual X X ch).1
  have nz : third (D 0) (X + X) ≠ 0 := by
    have e : third (D 0) (X + X) = third (D 0) X + third (D 0) X := by simp [third]
    rw [e,show third (D 0) X = 6 from cubic_third]
    have hu : IsUnit (12 : Field) := by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr
        (by norm_num : (12 : ℝ) ≠ 0)).map (algebraMap ℝ Field)
    norm_num
    exact hu.ne_zero
  rw [ward,ward,sub_right_inj] at eq
  exact (div_left_inj' (by norm_num : (12 : ℝ) ≠ 0)).mp (smul_left_injective ℝ nz eq)

end
end FromAxioms.BoundaryTransport
