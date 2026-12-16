import FromAxioms.BitProtocols
import FromAxioms.ProbeModels
import FromAxioms.SourceLinks

/-!
# Compatible probabilities and nonidentifiability

A fixed table of bounded frame-independent probabilities realizes all
compatible low-frequency tests. This constructs a mathematical model
for the protocol hypotheses. It does not establish that a particular
beam or collision is physically accessible.
-/
namespace FromAxioms.ProtocolModels
open Filter Topology SourceNode ModelOperations BitProtocols TransitionMeter
  Charges ChargeTests RayEmission
noncomputable section

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {O : Operations W}
  (d : Bit O) (a1 : A1 O) (a12 : A12 O)

def table (_ : ℝ) (q : ℂ × O.effects) (_ : Unit) :=
  q.2.val (record d a1 q.1)

theorem valid (i q e) : table d a1 i q e ∈ Set.Icc (0:ℝ) 1 :=
  O.valid _ q.2.property (record d a1 q.1).property

theorem invariant : A19 (table d a1) := fun _ _ _ _ => rfl

/-- The same available tests are used for every event. Arbitrary
regular backgrounds may vary with the frame. -/
theorem realizes_limit {signal : ℝ → ℝ → ℂ} {z : ℂ}
    (common : ∀ a, Tendsto (signal a) (𝓝[>] 0) (𝓝 z)) :
    realizes d a1 (table d a1) signal := by
  intro f hf
  refine ⟨id,fun _ => (z,⟨f,hf⟩),fun _ => (),fun a _ => ?_⟩
  have cont : Continuous (output d f) :=
    continuous_const.add (TransitionMeter.continuous.mul continuous_const)
  have lim := (cont.tendsto _).comp (common a)
  simpa only [table,response,Function.comp_def,sub_self] using
    lim.const_sub (output d f z)

include a12 in
theorem beam_iff {ι : Type} [Fintype ι] (beam : Beam ι) (w : ι → ℂ) :
    realizes d a1 (table d a1) (fun a => signal beam w (Gauge.shiftFrame a 0)) ↔
    ∑ i, w i = 0 := by
  refine ⟨fun h => cancel d a1 a12 _ (invariant d a1) h (SoftDetector.amplitude beam w),?_⟩
  intro hz
  apply realizes_limit d a1 (z := SoftDetector.base beam w)
  intro a
  simpa only [hz,mul_zero,add_zero] using SoftDetector.amplitude beam w a

include a12 in
theorem probe_iff (l : List Kind) (u : ℝ) :
    BitProtocols.probe d a1 (table d a1) l u ↔ FluxPump.admits l 0 u := by
  refine ⟨flux d a1 a12 _ (invariant d a1),?_⟩
  intro h
  apply h.mono
  rintro n ⟨m,P,E,hE⟩
  refine ⟨m,P,FrameDetector.parallel _,(beam_iff d a1 a12 _ _).mpr ?_⟩
  rw [← Complex.ofReal_sum,← funext hE,FluxPump.closed,Complex.ofReal_zero]

include a12 in
theorem family_iff {m : ℕ} (hm : 0 < m) (q r : ℝ) :
    (BitProtocols.probe d a1 (table d a1) (copies m (family q r)) 0 ∧
      BitProtocols.probe d a1 (table d a1) (copies m (family q r)) 1) ↔
      q = 2/3 ∧ r = -1 := by
  rw [probe_iff d a1 a12,probe_iff d a1 a12,FluxPump.family_iff hm]

open ProbeModels

theorem extra_species {Frame Protocol Event : Type*} (p : Frame → Protocol → Event → ℝ)
    (l : List Kind) (y u : ℝ) :
    extra y l ≠ l ∧
    (BitProtocols.probe d a1 p (extra y l) u ↔ BitProtocols.probe d a1 p l u) := by
  exact ⟨distinct _ _,by simp only [BitProtocols.probe,cell]⟩

include a12 in
theorem collision_iff (C : SpinTwoDetector.Collision) (x y : ℝ) :
    realizes d a1 (table d a1) (SpinTwoDetector.signal C x y) ↔ x = y := by
  refine ⟨equal_couplings d a1 a12 _ (invariant d a1) C x y,?_⟩
  rintro rfl
  apply realizes_limit d a1 (z := SpinTwoDetector.factor C x x 0)
  intro a
  have lim := SpinTwoDetector.amplitude C x x a
  rw [SpinTwoDetector.linear] at lim
  simpa only [SpinTwoDetector.change,sub_self,mul_zero,add_zero] using lim

end
end FromAxioms.ProtocolModels
