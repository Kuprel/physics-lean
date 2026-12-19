import math.RayEmission
import math.TransitionMeter
import math.PolarizationRates

/-!
# A detector for charge conservation

Start with a reconstructed two-level experiment and compare its yes
probability on one source as viewed in different frames. Apply frame symmetry to
the same physical run, never to all mathematical preparations. The
Fourier response of the source is supplied by straight trajectories.
The detector compares no phases and is never asked to measure a
longitudinal photon. The Lorentz transformations fix its null ray.

The existence of sources described by the crossing model in arbitrarily
large compatible volumes is a physical input. We exhibit both a compatible
implementation and a failure of frame independence for a single net charge.
-/
namespace Theory.FrameDetector
open Filter Topology TransitionMeter RayEmission Gauge ModelOperations
open HigherSpin (soft mink)
noncomputable section

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {O : Operations W} (D : Meter O)
    {ι : Type} [Fintype ι] (B : Beam ι) (w : ι → ℂ)

/-- The actual probability read out at positive frequency. -/
def odds (L : Frame) (ω : ℝ) := D.test (D.prepare (signal B w L ω))

theorem probability (L : Frame) (ω : ℝ) : odds D B w L ω ∈ Set.Icc (0:ℝ) 1 :=
  O.valid _ D.available (D.possible _)

/-- Frame agreement on detector events. The reference frame is included
alongside the allowed observers, for each positive frequency. -/
def protocol (L : {L : Frame // observer L ∨ L = 1}) (ω : Set.Ioi (0:ℝ)) (_ : Unit) :=
  odds D B w L.val ω.val

/-- A simple source with parallel trajectories and a nonzero regular
background. It gives a signal even if the total crossing charge is zero. -/
def parallel (ι : Type) : Beam ι where
  p := fun _ => ![1,0,0,0]
  real := by intro; rw [qC,HigherSpin.mink_vec]; norm_num
  away := by intro; rw [qC,HigherSpin.mink_vec]; norm_num
  background := fun _ _ => 1
  regular := fun _ => continuousAt_const

/-- The two comparisons may use different positive frequencies. Each
one only needs to hold arbitrarily close to zero, in one direction. -/
def NoGain (c : ℂ) : Prop :=
  ∃ᶠ ω in 𝓝[>] (0 : ℝ), odds D B w (shiftFrame c.re c.im) ω ≤ odds D B w 1 ω

theorem intensity_le (c : ℂ) (h : NoGain D B w c) :
    ‖soft 1 w B.p qC (pol + c • qC)‖^2 ≤ ‖soft 1 w B.p qC pol‖^2 := by
  have hl := factor B w c.re c.im
  rw [Complex.re_add_im] at hl
  have bound := le_of_tendsto_of_tendsto_of_frequently
    ((TransitionMeter.continuous.tendsto _).comp hl)
    ((TransitionMeter.continuous.tendsto _).comp (rest B w))
    (by simpa only [NoGain,odds,D.born,Function.comp_apply] using h)
  rw [click,click,div_le_div_iff₀ (by positivity) (by positivity)] at bound
  linarith

/-- The contrast is a sum of two nonpositive increments, yet the
polarization identity makes it twice a squared norm. -/
theorem conservation_of_two (plus : NoGain D B w 1) (minus : NoGain D B w (-1)) :
    ∑ i, w i = 0 := by
  let G : RegulatedWard.Geometry ι := ⟨B.p,qC,pol,B.away⟩
  have diff := PolarizationRates.difference G w 0
  simp only [PolarizationRates.contrast,PolarizationRates.intensity,G,
    add_zero,zero_smul] at diff
  have hz : ‖∑ i, w i‖^2 = 0 := by
    linarith [intensity_le D B w _ plus,intensity_le D B w _ minus,sq_nonneg ‖∑ i, w i‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-- One comparison can fail to detect a net charge. On this line the
positive shift cancels the entire leading signal. -/
theorem one_shift_insufficient :
    ∃ A : Beam Unit, NoGain D A (fun _ => 1) 1 ∧ ¬ NoGain D A (fun _ => 1) (-1) := by
  let A : Beam Unit := {
    p := fun _ => ![1,1,0,0]
    real := by intro; rw [qC,HigherSpin.mink_vec]; norm_num
    away := by intro; rw [qC,HigherSpin.mink_vec]; norm_num
    background := fun _ _ => 0
    regular := fun _ => continuousAt_const }
  have base : soft 1 (fun _ => 1) A.p qC pol = -1 := by
    simp [soft,A,qC,pol,HigherSpin.mink_vec]
  have shifted : soft 1 (fun _ => 1) A.p qC (pol + (1 : ℂ) • qC) = 0 := by
    simp only [soft,HigherSpin.mink_add_smul]
    simp [A,qC,pol,HigherSpin.mink_vec]
  have hl := factor A (fun _ => 1) (1 : ℂ).re (1 : ℂ).im
  rw [Complex.re_add_im,shifted] at hl
  have hr := rest A (fun _ => 1)
  rw [base] at hr
  have pos : NoGain D A (fun _ => 1) 1 := by
    have small := ((TransitionMeter.continuous.tendsto _).comp hl).eventually_lt_const
      (show click 0 < 1/4 by norm_num [click])
    have large := ((TransitionMeter.continuous.tendsto _).comp hr).eventually_const_lt
      (show 1/4 < click (-1) by norm_num [click])
    apply Eventually.frequently
    filter_upwards [small,large] with ω ho hi
    simpa only [odds,D.born,Function.comp_apply] using (ho.trans hi).le
  exact ⟨A,pos,fun minus => by simpa using conservation_of_two D A _ pos minus⟩

theorem intensity_eq_of_sum (h : ∑ i, w i = 0) (c : ℂ) :
    ‖soft 1 w B.p qC (pol + c • qC)‖^2 = ‖soft 1 w B.p qC pol‖^2 := by
  let G : RegulatedWard.Geometry ι := ⟨B.p,qC,pol,B.away⟩
  have eq := PolarizationRates.shifted G w c
  rw [h,mul_zero,add_zero] at eq
  exact congrArg (fun z : ℂ => ‖z‖^2) eq

theorem parallel_odds (h : ∑ i, w i = 0) (L : Frame) (ω : ℝ) :
    odds D (parallel ι) w L ω = odds D (parallel ι) w 1 ω := by
  have he (K : Frame) : signal (parallel ι) w K ω = Complex.I * ω := by
    simp only [signal,line,parallel,← Finset.sum_mul,h,zero_mul,zero_add,mul_one]
  rw [odds,odds,he,he]

open Charges ChargeTests ChiralMeasure

/-- A pair of one-sided detector tests on an unbounded set of volumes. -/
def twoShifts (l : List Kind) (u : ℝ) :=
  ∃ᶠ n in atTop, ∃ (m : ℕ) (P : FluxPump.Profile (Fin (m+1))) (A : Beam (Fin (m+1))),
    let weights := fun i => (FluxPump.matter P l n 0 u i : ℂ)
    NoGain D A weights 1 ∧ NoGain D A weights (-1)

theorem twoShifts_iff (l : List Kind) (u : ℝ) :
    twoShifts D l u ↔ FluxPump.admits l 0 u := by
  rw [FluxPump.admits_iff_balanced]
  constructor
  · intro h
    apply h.mono
    rintro n ⟨m,P,A,h₁,h₂⟩
    have hz := conservation_of_two D A _ h₁ h₂
    rw [← Complex.ofReal_sum,Complex.ofReal_eq_zero] at hz
    exact ⟨m,P,hz⟩
  · intro h
    apply h.mono
    rintro n ⟨m,P,hz⟩
    have agree (c : ℂ) :
        NoGain D (parallel _) (fun i => (FluxPump.matter P l n 0 u i : ℂ)) c := by
      apply Eventually.frequently
      exact Eventually.of_forall fun ω =>
        (parallel_odds D _ (by rw [← Complex.ofReal_sum,hz,Complex.ofReal_zero]) _ ω).le
    exact ⟨m,P,parallel _,agree _,agree _⟩

theorem family_of_two_shifts {m : ℕ} (hm : 0 < m) (q r : ℝ) :
    (twoShifts D (copies m (family q r)) 0 ∧ twoShifts D (copies m (family q r)) 1) ↔
      Consistent (family q r) := by
  rw [twoShifts_iff,twoShifts_iff,FluxPump.family_iff hm q r,charges_forced]

/-- For any allowed matter list and a positive number of copies, the two
tests at weak weights `u = 0` and `u = 1`, with no colour background,
force the weak and cubic hypercharge sums to vanish. -/
theorem sums_of_two_shifts {m : ℕ} (hm : 0 < m) {l : List Kind} (hl : AnomalyTraces.Allowed l)
    (h₀ : twoShifts D (copies m l) 0) (h₁ : twoShifts D (copies m l) 1) :
    weakSum l = 0 ∧ cubicSum l = 0 := by
  have test (u : ℝ) (h : twoShifts D (copies m l) u) :
      6*0^2 * strongSum l + 6*u^2 * weakSum l + cubicSum l = 0 :=
    FluxPump.separate hl 0 u (FluxPump.copies hm ((twoShifts_iff D _ u).mp h))
  have cubic : cubicSum l = 0 := by simpa using test 0 h₀
  have weak := test 1 h₁
  rw [cubic] at weak
  exact ⟨by linarith,cubic⟩
end
end Theory.FrameDetector
