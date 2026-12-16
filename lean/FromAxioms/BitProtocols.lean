import FromAxioms.SourceNode
import FromAxioms.SoftDetector
import FromAxioms.SpinTwoDetector

/-!
# Low frequency tests without an exact quantum detector

The bit records two distinguishable preparations. Its output is a
classical mixture with signal-dependent weight. A1 permits the mixture,
A12 supplies just one test of nonzero contrast, and A19 equates the
observed event probabilities. No closure of the test set or exact
projection measurement is used. The physical response to each source
and the identification of protocols across frames remain inputs.
-/
namespace FromAxioms.BitProtocols
open Filter Topology ModelOperations TransitionMeter
noncomputable section

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {O : Operations W}

structure Bit (O : Operations W) where
  low : O.states
  high : O.states
  distinct : ∃ e : Module.Dual ℝ W, Set.MapsTo e O.states (Set.Icc 0 1) ∧
    e low < e high

variable (B : Bit O) (a1 : SourceNode.A1 O) (a12 : SourceNode.A12 O)

include a12 in
theorem contrast : ∃ f ∈ O.effects, f B.low < f B.high := by
  obtain ⟨e,he,lt⟩ := B.distinct
  obtain ⟨f,hf,h⟩ := a12 e he ((e B.high-e B.low)/2) (by linarith)
  exact ⟨f,hf,by linarith [(abs_lt.mp (h _ B.low.property)).2,
    (abs_lt.mp (h _ B.high.property)).1]⟩

def record (z : ℂ) : O.states :=
  ⟨(1-click z) • (B.low : W) + click z • (B.high : W),
    a1 B.low.property B.high.property
      (sub_nonneg.mpr ((div_le_one (by positivity : 0 < 1+‖z‖^2)).mpr (by linarith)))
      (by unfold click; positivity) (by ring)⟩

def output (f : Module.Dual ℝ W) (z : ℂ) :=
  f B.low + click z * (f B.high - f B.low)

theorem response (f : Module.Dual ℝ W) (z : ℂ) :
    f (record B a1 z) = output B f z := by
  simp only [record,output,map_add,map_smul,smul_eq_mul]
  ring

variable {Frame Protocol Event : Type*} (prob : Frame → Protocol → Event → ℝ)
  (a19 : SourceNode.A19 prob)

/-- The same protocol and event labels serve all three frame settings.
An error vanishing at low frequency is allowed in each frame. -/
def realizes (signal : ℝ → ℝ → ℂ) : Prop :=
  ∀ f ∈ O.effects, ∃ (frame : ℝ → Frame) (run : ℝ → Protocol) (yes : ℝ → Event),
    ∀ a : ℝ, a = 0 ∨ a = 1 ∨ a = -1 →
      Tendsto (fun ω => prob (frame a) (run ω) (yes ω) - f (record B a1 (signal a ω)))
        (𝓝[>] 0) (𝓝 0)

include a12 a19 in
theorem equal_rates {signal : ℝ → ℝ → ℂ} {z : ℝ → ℂ}
    (model : realizes B a1 prob signal)
    (limit : ∀ a, Tendsto (signal a) (𝓝[>] 0) (𝓝 (z a)))
    (a : ℝ) (ha : a = 1 ∨ a = -1) : ‖z a‖^2 = ‖z 0‖^2 := by
  obtain ⟨f,hf,hlt⟩ := contrast B a12
  obtain ⟨frame,run,yes,h⟩ := model f hf
  have read (a : ℝ) (ha : a = 0 ∨ a = 1 ∨ a = -1) :
      Tendsto (fun ω => prob (frame 0) (run ω) (yes ω)) (𝓝[>] 0)
        (𝓝 (output B f (z a))) := by
    have cont : Continuous (output B f) :=
      continuous_const.add (TransitionMeter.continuous.mul continuous_const)
    have H := (h a ha).add ((cont.tendsto _).comp (limit a))
    simp only [response,Function.comp_def,sub_add_cancel,zero_add] at H
    exact H.congr fun _ => a19 _ _ _ _
  have e := tendsto_nhds_unique (read a (.inr ha)) (read 0 (.inl rfl))
  simp only [output,add_right_inj] at e
  exact (TransitionMeter.same _ _).mp (mul_right_cancel₀ (sub_pos.mpr hlt).ne' e)

include a12 a19 in
theorem cancel {signal : ℝ → ℝ → ℂ} {z d : ℂ}
    (model : realizes B a1 prob signal)
    (limit : ∀ a : ℝ, Tendsto (signal a) (𝓝[>] 0) (𝓝 (z + (a:ℂ)*d))) : d = 0 := by
  have eq (a : ℝ) (ha : a = 1 ∨ a = -1) :
      ‖z + (a:ℂ)*d‖^2 = ‖z‖^2 := by
    simpa only [Complex.ofReal_zero,zero_mul,add_zero] using
      equal_rates B a1 a12 prob a19 (z := fun b => z + (b:ℂ)*d) model limit a ha
  have hp := eq 1 (.inl rfl)
  have hm := eq (-1) (.inr rfl)
  simp only [Complex.ofReal_one,Complex.ofReal_neg,neg_one_mul,one_mul,← sub_eq_add_neg] at hp hm
  have hq := parallelogram_law_with_norm ℂ z d
  rw [hp,hm] at hq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))

open RayEmission Charges ChargeTests ChiralMeasure
def probe (l : List Kind) (u : ℝ) :=
  ∃ᶠ n in atTop, ∃ (m : ℕ) (P : FluxPump.Profile (Fin (m+1))) (A : Beam (Fin (m+1))),
    realizes B a1 prob (fun a => signal A (fun i => (FluxPump.matter P l n 0 u i : ℂ))
      (Gauge.shiftFrame a 0))

include a12 a19 in
theorem flux {l : List Kind} {u : ℝ} (tests : probe B a1 prob l u) :
    FluxPump.admits l 0 u := by
  apply tests.mono
  rintro n ⟨m,P,A,hA⟩
  have hz := cancel B a1 a12 prob a19 hA (SoftDetector.amplitude A _)
  rw [← Complex.ofReal_sum,Complex.ofReal_eq_zero] at hz
  exact ⟨m,P,FluxPump.route P 0 l n 0 u (by rw [← FluxPump.net P,hz,zero_div])⟩

include a12 a19 in
theorem gauge_anomaly_cancellation {m : ℕ} (hm : 0 < m) {q r : ℝ}
    (test₀ : probe B a1 prob (copies m (family q r)) 0)
    (test₁ : probe B a1 prob (copies m (family q r)) 1) :
    Consistent (family q r) ∧ q = 2/3 ∧ r = -1 := by
  have h := (FluxPump.family_iff hm q r).mp
    ⟨flux B a1 a12 prob a19 test₀,flux B a1 a12 prob a19 test₁⟩
  exact ⟨(charges_forced q r).mpr h,h⟩

open SpinTwoDetector

include a12 a19 in
theorem equal_couplings (C : Collision) (x y : ℝ)
    (test : realizes B a1 prob (SpinTwoDetector.signal C x y)) : x = y := by
  have h : change C x y = 0 := cancel B a1 a12 prob a19 (z := factor C x y 0) test
    (fun a => by rw [← linear]; exact SpinTwoDetector.amplitude _ _ _ _)
  exact Complex.ofReal_inj.mp (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr C.moving))
      (sub_ne_zero.mpr (HigherSpin.phase_ne_one _ C.deflect)))))

end
end FromAxioms.BitProtocols
