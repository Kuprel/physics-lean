import FromAxioms.FrameDetector

/-!
# Three low-frequency readings of the reconstructed detector

At fixed volume compare the unshifted probability with the probabilities
in two opposite frames. Only agreement in the limit is required. These
are three settings, each sampled as frequency approaches zero. The
regular part of the signal can depend on the observer.
-/
namespace FromAxioms.SoftDetector
open Filter Topology ModelOperations Gauge RayEmission TransitionMeter FrameDetector
open HigherSpin (soft)
noncomputable section

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {O : Operations W} (D : Meter O)
    {ι : Type} [Fintype ι] (B : Beam ι) (w : ι → ℂ)

def read (a ω : ℝ) := odds D B w (shiftFrame a 0) ω

def agrees := ∀ a : ℝ, a = 1 ∨ a = -1 →
  Tendsto (fun ω => read D B w a ω - read D B w 0 ω) (𝓝[>] 0) (𝓝 0)

theorem from_run (h : sameRun D B w) : agrees D B w := by
  intro a _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω
  rw [read,read,shiftFrame_zero,(sameRun_iff D B w).mp h _ (allowed a 0) ω hω,sub_self]

def base := soft 1 w B.p qC pol

theorem amplitude (a : ℝ) :
    Tendsto (signal B w (shiftFrame a 0)) (𝓝[>] 0)
      (𝓝 (base B w + (a:ℂ) * ∑ i, w i)) := by
  let G : RegulatedWard.Geometry ι := ⟨B.p,qC,pol,B.away⟩
  have he : soft 1 w B.p qC (pol + (a:ℂ) • qC) = base B w + (a:ℂ) * ∑ i, w i :=
    PolarizationRates.shifted G w a
  rw [← he]
  simpa only [Complex.ofReal_zero,zero_mul,add_zero] using factor B w a 0

theorem probability_limit (a : ℝ) :
    Tendsto (read D B w a) (𝓝[>] 0)
      (𝓝 (click (base B w + (a:ℂ) * ∑ i, w i))) := by
  unfold read odds
  simpa only [D.born,Function.comp_def] using
    (TransitionMeter.continuous.tendsto _).comp (amplitude B w a)

theorem compare (a : ℝ) :
    Tendsto (fun ω => read D B w a ω - read D B w 0 ω) (𝓝[>] 0)
      (𝓝 (click (base B w + (a:ℂ) * ∑ i, w i) - click (base B w))) := by
  simpa only [Complex.ofReal_zero,zero_mul,add_zero] using
    (probability_limit D B w a).sub (probability_limit D B w 0)

/-- The comparison can be restricted to any sequence tending to zero
from above. Only probability differences enter the test. -/
theorem sampled {ω : ℕ → ℝ} (hs : Tendsto ω atTop (𝓝[>] 0)) :
    (∀ a : ℝ, a = 1 ∨ a = -1 →
      Tendsto (fun n => read D B w a (ω n) - read D B w 0 (ω n)) atTop (𝓝 0)) ↔
      ∑ i, w i = 0 := by
  constructor
  · intro h
    have eq (a : ℝ) (ha : a = 1 ∨ a = -1) :
        ‖base B w + (a:ℂ) * ∑ i, w i‖^2 = ‖base B w‖^2 :=
      (TransitionMeter.same _ _).mp (sub_eq_zero.mp
        (tendsto_nhds_unique ((compare D B w a).comp hs) (h a ha)))
    have hp := eq 1 (Or.inl rfl)
    have hm := eq (-1) (Or.inr rfl)
    simp only [Complex.ofReal_one,Complex.ofReal_neg,neg_one_mul,one_mul,← sub_eq_add_neg] at hp hm
    have hd := parallelogram_law_with_norm ℂ (base B w) (∑ i, w i)
    rw [hp,hm] at hd
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : ‖∑ i, w i‖^2 = 0))
  · intro he a _
    simpa only [he,mul_zero,add_zero,sub_self,Function.comp_def] using
      (compare D B w a).comp hs

theorem iff_zero : agrees D B w ↔ ∑ i, w i = 0 := by
  constructor
  · intro h
    have ht : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n => show (0:ℝ) < 1 / ((n:ℝ)+1) by positivity⟩
    exact (sampled D B w ht).mp (fun a ha => (h a ha).comp ht)
  · intro he a _
    simpa only [he,mul_zero,add_zero,sub_self] using compare D B w a

/-- A frame-dependent regular signal is visible at positive frequencies
even when the three limiting readings agree. -/
def exampleBeam : Beam Unit :=
  { parallel Unit with
    background := fun L _ => (L 0 1 : ℂ)
    regular := fun _ => continuousAt_const }

theorem strict :
    agrees D exampleBeam (fun _ => 0) ∧ ¬sameRun D exampleBeam (fun _ => 0) := by
  refine ⟨(iff_zero _ _ _).mpr (by simp),fun h => ?_⟩
  have he := (sameRun_iff D exampleBeam _).mp h _ (allowed 1 0) 1 one_pos
  simp only [odds,D.born,TransitionMeter.same] at he
  norm_num [signal,line,exampleBeam,shiftFrame,norm_mul] at he

open Charges ChargeTests ChiralMeasure

/-- A given ray experiment may agree only asymptotically. -/
def probe (l : List Kind) (u : ℝ) :=
  ∃ᶠ n in atTop, ∃ (m : ℕ) (P : FluxPump.Profile (Fin (m+1))) (A : Beam (Fin (m+1))),
    agrees D A (fun i => (FluxPump.matter P l n 0 u i : ℂ))

theorem compatible (l : List Kind) (u : ℝ) :
    probe D l u ↔ FrameDetector.probe D l u := by
  constructor
  · intro h
    apply h.mono
    rintro n ⟨m,P,A,ha⟩
    exact ⟨m,P,parallel _,(parallel_iff D _).mpr ((iff_zero D A _).mp ha)⟩
  · intro h
    apply h.mono
    rintro n ⟨m,P,A,ha⟩
    exact ⟨m,P,A,from_run D _ _ ha⟩

theorem gauge_anomaly_cancellation {m : ℕ} (hm : 0 < m) (q r : ℝ) :
    (probe D (copies m (family q r)) 0 ∧ probe D (copies m (family q r)) 1) ↔
      Consistent (family q r) := by
  rw [compatible,compatible,family_test D hm,charges_forced]

end
end FromAxioms.SoftDetector
