import FromAxioms.ScatteringReadings
import FromAxioms.ScalarLeg

/-!
# A scalar experiment with a detectable pole

The two binary tests stay in range even for large drive. Their linear
response at zero detects a nonzero pole. The four external particles
are those of the right-angle example in ExchangeRadiation.
-/

namespace FromAxioms.ScatteringExample
noncomputable section
open Forces QEDScattering Emission SoftShell HigherSpin ScalarExchange Filter Topology
  TreePoles ScatteringReadings SourceNode

def test (w : ℂ) (b : Bool) : ℝ :=
  if ‖w‖ ≤ 1 then ((if b then w.im else w.re) + 1)/2 else 1/2

theorem valid (w : ℂ) (b : Bool) : test w b ∈ Set.Icc (0:ℝ) 1 := by
  unfold test
  split
  · next h =>
    have re := abs_le.mp ((Complex.abs_re_le_norm w).trans h)
    have im := abs_le.mp ((Complex.abs_im_le_norm w).trans h)
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true, Set.mem_Icc] <;>
      constructor <;> linarith
  · norm_num

def signal (c : ℂ) (t z : ℝ) := (2:ℂ)⁻¹ * Complex.exp (z * (c / t))
def samples (c : ℂ) : Readings
  | none => test 2⁻¹
  | some (t,z) => test (signal c t z)

theorem reads (c : ℂ) (t : ℝ) : output (samples c) t =ᶠ[𝓝 0] signal c t := by
  have lt : ‖signal c t 0‖ < 1 := by norm_num [signal]
  have hc : Continuous (signal c t) := by unfold signal; fun_prop
  filter_upwards [hc.norm.continuousAt.eventually (gt_mem_nhds lt)] with z hz
  apply Complex.ext <;> simp [output, decode, samples, test, le_of_lt hz] <;> ring

theorem sensitivity {p v : Four} {m : ℝ} (hp : minkowski p p = -m^2)
    (hv : minkowski v v = 0) (ha : minkowski p v ≠ 0) :
    Stable (sweep (Scalar.D p m) 1 v) := by
  let a := 2 * minkowski p v
  have hn : a ≠ 0 := mul_ne_zero two_ne_zero ha
  have eq : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x, sweep (Scalar.D p m) 1 v h x = a • x := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    intro x
    have ray := congrFun (Scalar.ray hp hv) h
    simp [sweep,ray,a]
    exact inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (show 0 < h from hh).ne') _
  constructor
  · refine ⟨‖a⁻¹‖₊,fun x => ?_⟩
    filter_upwards [eq] with h he
    rw [he,coe_nnnorm, ← norm_smul, inv_smul_smul₀ hn]
  · intro y
    refine ⟨a⁻¹ • y,?_⟩
    filter_upwards [eq] with h he
    rw [he, smul_inv_smul₀ hn, sub_self,norm_zero]
    positivity

variable {ι : Type*} [Fintype ι] (k : Labels ι)
def line (i : ι) := k.weights i * mink (vec (k.p i)) pol / mink (vec (k.p i)) (vec k.q)
def factor := ∑ i, line k i

def device : Data (fun _ : ι => ℂ) ℝ where
  u _ := 1
  D i := Scalar.D (k.p i) (k.m i)
  P _ := 1
  J i := Scalar.J (k.p i) 1 (k.g i)
  H := (2:ℂ)⁻¹ • ContinuousMultilinearMap.mkPiAlgebra ℂ ι ℂ
  F := Prod.snd
  branch _ := 0
  read a := (2:ℂ)⁻¹ * ∏ i, a.1.2.2 i
  trial t z i := Complex.exp (z * (line k i / t))

theorem measured (h : Allowed k) (axis : k.q = Gauge.q) (i : ι) (t : ℝ) (ht : t ≠ 0) :
    Tendsto (fun z : ℝ => z⁻¹ • (device k).D i (t • k.s i • k.q)
      ((device k).trial t z i - (device k).u i)) (𝓝[≠] 0)
      (𝓝 ((device k).J i (t • k.s i • k.q) pol)) := by
  let d := (device k).D i (t • k.s i • k.q)
  have dh : HasDerivAt (fun z : ℝ => (device k).trial t z i) (line k i / t) 0 := by
    simpa [device] using! ((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const
      (line k i / t)).cexp
  have hz : (device k).trial t 0 i = (device k).u i := by simp [device]
  have hd := ((d.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 dh).tendsto_slope_zero
  have hv : minkowski (k.s i • k.q) (k.s i • k.q) = 0 := by simp [map_smul,h.null]
  have eq : d (line k i / t) = (device k).J i (t • k.s i • k.q) pol := by
    have ray := congrFun (Scalar.ray (h.shell i) hv) t
    have tr : mink (vec k.q) pol = 0 := by rw [axis,light]; exact helicity.1
    have po : vec (k.p i + t • k.s i • k.q) =
        vec (k.p i) + ((t:ℂ) * (k.s i:ℂ)) • vec k.q := by
      ext l; simp [vec]; ring
    change Scalar.D _ _ _ _ = TreePoles.current _ _ _ * (k.g i * 1)
    have keep : mink (vec (k.p i) + ((t:ℂ) * (k.s i:ℂ)) • vec k.q) pol =
        mink (vec (k.p i)) pol := by
      simp only [mink, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at tr ⊢
      linear_combination (t:ℂ) * (k.s i:ℂ) * tr
    rw [ray, TreePoles.current, po, keep]
    have tn := Complex.ofReal_ne_zero.mpr ht
    have ha := Complex.ofReal_ne_zero.mpr (h.away i)
    simp only [smul_apply, one_apply_eq_self, Complex.real_smul,smul_eq_mul,line,
      Labels.weights,dot,map_smul]
    rcases h.sign i with hs | hs <;> rw [hs] <;> push_cast <;> field_simp <;> ring
  rw [← eq]
  simpa only [Function.comp_apply, zero_add,hz,ContinuousLinearMap.coe_restrictScalars',
    ← map_sub] using hd

theorem calibrated (h : Allowed k) (axis : k.q = Gauge.q) :
    Calibration k 0 pol (device k) (samples (factor k)) := by
  have hv (i : ι) : minkowski (k.s i • k.q) (k.s i • k.q) = 0 := by
    simp [map_smul,h.null]
  refine ⟨?_,fun i => Scalar.shell (h.shell i) 1,fun i => one_mul _,?_,?_,?_,?_,?_,
    continuousAt_const,contDiffAt_snd,?_,?_,?_,?_,?_⟩
  · rintro (_ | ⟨t,z⟩) b <;> apply valid
  · intro i
    change ContDiffAt ℝ 2 (fun t : ℝ => Scalar.D _ _ (t • k.s i • k.q)) 0
    rw [Scalar.ray (h.shell i) (hv i)]
    fun_prop
  · intro i
    apply sensitivity (h.shell i) (hv i)
    rcases h.sign i with hs | hs <;> simp [hs,h.away]
  · intro i
    rw [pow_zero,mul_one]
    exact Scalar.ward (h.shell i) 1 (k.g i)
  · exact fun i => Scalar.source _ _ _ _ 0
  · exact Eventually.of_forall fun _ => rfl
  · change ContDiffAt ℝ 2 (fun a : Internal.Inputs (fun _ : ι => ℂ) × ℝ =>
      (2:ℂ)⁻¹ * ∏ i, a.1.2.2 i) _
    fun_prop
  · constructor
    · refine ⟨1,fun x => ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [kick,device,inv_mul_cancel_left₀ (show 0 < t from ht).ne']
    · intro x
      refine ⟨x,?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [kick,device,inv_mul_cancel_left₀ (show 0 < t from ht).ne']
      positivity
  · exact Eventually.of_forall fun _ => rfl
  · norm_num [decode, samples, test, Data.value, device]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine ⟨?_,fun i => measured k h axis i t (show 0 < t from ht).ne',?_⟩
    · ext i; simp [device]
    filter_upwards [reads (factor k) t] with z hz
    rw [hz]
    change signal _ _ _ = (2:ℂ)⁻¹ * ∏ i, Complex.exp ((z:ℂ) * (line k i / t))
    rw [← Complex.exp_sum,signal,factor,Finset.sum_div,Finset.mul_sum]

/-- A frame-independent measurement with a nonzero hard signal.
The contacts use the kinematics of the charged four-leg example. -/
def labels : Labels (Fin 4) :=
  ⟨electromagnetic.p,electromagnetic.q,electromagnetic.mass,ScalarExchange.sign,
    fun i => electromagnetic.charge i⟩

theorem example_frames :
    ∃ (d : ℝ × ℝ → Data (fun _ : Fin 4 => ℂ) ℝ) (r : ℝ × ℝ → Readings),
      A19 r ∧ A19.scatteringFrames labels 0 d r ∧
      Expansion (amplitude (r (0,0))) (3/10 + 3/10 * Complex.I) := by
  have h : Allowed labels :=
    ⟨(channel ![2,1,1,2]).null,(channel ![2,1,1,2]).shell,by intro i;fin_cases i <;>
      norm_num [labels,ScalarExchange.sign,Forces.vec4_2,Forces.vec4_3],(channel ![2,1,1,2]).away⟩
  have same (f : ℝ × ℝ) : factor (labels.move f) = factor labels := by
    have eq := (Gauge.soft_frame_invariance_at_iff 1 _ _).mpr
      (TreePoles.invariant examples.1) f.1 f.2
    simpa only [factor,line,Labels.move,Labels.weights,labels,soft,pow_one,
      Model.P,Model.weights,vec_rotate,show vec electromagnetic.q = HigherSpin.qUp from light] using eq
  let r := samples (factor labels)
  have diff : r none false ≠ 1/2 := by norm_num [r,samples,test]
  refine ⟨fun f => device (labels.move f),fun _ => r,fun _ _ _ _ => rfl,
    ⟨h,rfl,⟨false,diff⟩,fun f => ?_⟩,?_⟩
  · rw [show r = samples (factor (labels.move f)) from congrArg samples (same f).symm]
    exact calibrated _ (h.move rfl f) rfl
  have sig := expansion (k := labels) (j := 0) (e := pol) (d := device labels)
    (r := r) ⟨h,calibrated _ h rfl⟩
  convert sig using 1
  simp only [r,soft,Fin.sum_univ_four,Labels.weights,labels,Function.comp_apply,
    electromagnetic,collision,ScalarExchange.sign,Forces.vec4_2,Forces.vec4_3]
  norm_num [decode,samples,test,mink,pol,vec,Forces.vec4_2,Forces.vec4_3]
  ring

end
end FromAxioms.ScatteringExample
