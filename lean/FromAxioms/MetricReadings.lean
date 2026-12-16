import FromAxioms.FieldCalibration
import FromAxioms.WeakExamples

/-!
# The weak metric operator from finite measurements

Vary the drive at fixed momentum and subtract the undriven reading.
The detector need not be linear. Its first variation is a linear operator
and joint smoothness gives the four momentum derivatives needed for
the low energy estimate. The separate spectral test enters only afterwards.
-/
namespace FromAxioms
noncomputable section
open SourceNode WeakField VariationalResponse Forces Matrix Filter Topology Set

namespace MetricReadings

abbrev Device := Vec → Field → Field
abbrev Tests := Bool → Frame × Vec × Field × ℝ → Fin 4 × Fin 4 → ℝ

def change (D : Device) (k : Vec) (h : Field) (t : ℝ) : Field :=
  D k (t • h) - D k 0

def response (D : Device) : Symbol := fun k => fderiv ℝ (D k) 0

def Measured (D : Device) (K : Symbol) : Prop :=
  ∀ k h, Tendsto (fun t : ℝ => t⁻¹ • change D k h t) (𝓝[>] 0) (𝓝 (K k h))

def QuadraticError (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), |f t| ≤ C * t^2

/-- Difference of two ordered probes. -/
def skew (i j : Fin 4) : Field →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => x i j - x j i
    map_add' := by intros; simp only [Pi.add_apply]; ring
    map_smul' := by intros; simp [mul_sub] }

/-- Net momentum flux in column j, including the timelike sign. -/
def flux (k : Vec) (j : Fin 4) : Field →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => divergence k x j
    map_add' := by intros; simp [divergence,mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intros
      simp only [divergence,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring }

end MetricReadings

open MetricReadings

/-- A19 for a weak metric experiment. The two settings compare
a transformed measurement and a measurement in the transformed frame
through the same injective binary calibration. The two balance tests
bound errors on finite drives, before taking a derivative. -/
structure SourceNode.A19.metric (D : Device) (p : Tests) : Prop where
  drive : ∀ k, DifferentiableAt ℝ (D k) 0
  smooth : ContDiffAt ℝ 5 (Function.uncurry D) (0,0)
  valid : ∀ b z ij, p b z ij ∈ Icc (0:ℝ) 1
  calibrated : ∃ meter : ℝ → ℝ, Function.Injective meter ∧
    ∀ L : Frame, Wigner.IsFrame L → ∀ k h, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j,
      p false (L,k,h,t) (i,j) = meter (push L (change D k h t) i j) ∧
      p true (L,k,h,t) (i,j) = meter (change D (L *ᵥ k) (push L h) t i j)
  order : ∀ k h, Sym h → ∀ i j, QuadraticError (fun t => skew i j (change D k h t))
  balance : ∀ k h, Sym h → ∀ j, QuadraticError (fun t => flux k j (change D k h t))

namespace MetricReadings

variable {D : Device} {p : Tests} {K : Symbol}

theorem measured (test : A19.metric D p) : Measured D (response D) := by
  intro k h
  simpa only [zero_add,change,response] using
    ((test.drive k).hasFDerivAt.hasLineDerivAt h).tendsto_slope_zero_right

/-- Agreement on the directional readings fixes the whole symbol. -/
theorem identifies (test : A19.metric D p) (m : Measured D K) : K = response D := by
  funext k
  exact ContinuousLinearMap.ext fun h => tendsto_nhds_unique (m k h) (measured test k h)

theorem four_derivatives (test : A19.metric D p) : ContDiffAt ℝ 4 (response D) 0 :=
  ContDiffAt.fderiv (f := D) (g := fun _ => 0) test.smooth contDiffAt_const le_rfl

theorem frame_law (same : A19 p) (test : A19.metric D p) : Covariant (response D) := by
  obtain ⟨meter,inj,cal⟩ := test.calibrated
  intro L hl k h
  refine tendsto_nhds_unique_of_eventuallyEq (measured test _ _)
    (((push L).continuous.tendsto _).comp (measured test k h)) ?_
  filter_upwards [cal L hl k h] with t ht
  have eq : change D (L *ᵥ k) (push L h) t = push L (change D k h t) := by
    funext i j
    apply inj
    rw [← (ht i j).2,← (ht i j).1]
    exact same true false _ _
  simp only [Function.comp_apply,eq,map_smul]

/-- A finite imbalance of order at most t² makes no contribution
after division by t and passage to the weak limit. -/
theorem vanishes (m : Measured D K) {k : Vec} {h : Field} (q : Field →L[ℝ] ℝ)
    (small : QuadraticError (fun t => q (change D k h t))) : q (K k h) = 0 := by
  obtain ⟨C,bound⟩ := small
  have lim : Tendsto (fun t : ℝ => C*t) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ht.const_mul C
  apply abs_nonpos_iff.mp
  apply le_of_tendsto_of_tendsto ((q.continuous.tendsto _).comp (m k h)).abs lim
  filter_upwards [bound,self_mem_nhdsWithin] with t hb ht
  have hp : 0 < t := ht
  simp only [Function.comp_apply,map_smul,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hp]
  calc
    _ ≤ t⁻¹ * (C*t^2) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = C*t := by field_simp

theorem regular_metric_response (same : A19 p) (test : A19.metric D p) :
    Regular (response D) := by
  refine ⟨four_derivatives test,frame_law same test,?_,?_⟩
  · intro k h hh i j
    exact sub_eq_zero.mp (vanishes (measured test) (skew i j) (test.order k h hh i j))
  · intro k h hh j
    exact vanishes (measured test) (flux k j) (test.balance k h hh j)

/-- The result applies to any proposed symbol giving all the same readings. -/
theorem regular_of_measured (same : A19 p) (test : A19.metric D p) (m : Measured D K) :
    Regular K :=
  (identifies test m).symm ▸ regular_metric_response same test

theorem low_energy (same : A19 p) (test : A19.metric D p) :
    let K := response D
    ∃ R > 0, ∀ k : Vec, ‖k‖ ≤ R → ∀ h : Field, Sym h →
      ‖K k h - leading K k h‖ ≤ (‖iteratedFDeriv ℝ 4 K 0‖+1) * ‖k‖^4 / 6 * ‖h‖ :=
  (regular_metric_response same test).low_energy

/-- Spectrum coverage remains a separate input. Both the approximation
and the energy argument concern the operator of this same detector. -/
theorem gravity (same : A19 p) (test : A19.metric D p)
    {Ω : Set Vec} {E : ℝ} (hc : CoversWaves (response D) Ω)
    (hs : SpinTwoSpectrum.Covariant Ω) (hf : PremiseLinks.EnergyFloor (SpinTwoSpectrum.energies Ω) E) :
    let K := response D
    let a := shearCoeff K
    let c := traceCoeff K
    a ≠ 0 ∧ Generates (VariationalResponse.quadratic a (-a) c (-c) a) a (-a) c (-c) a ∧
    ∃ R > 0, ∀ k : Vec, ‖k‖ ≤ R → ∀ h : Field, Sym h →
      ‖K k h - (2*a) • einstein k h‖ ≤
        (‖iteratedFDeriv ℝ 4 K 0‖+1) * ‖k‖^4 / 6 * ‖h‖ := by
  have hm := (regular_metric_response same test).coverage.mp hc
  have hw := conserves (response D)
  have hn := SpinTwoSpectrum.nonzero hw hm hs hf
  have hr := SpinTwoSpectrum.reciprocal hw hm hs hf
  obtain ⟨R,hR,estimate⟩ := low_energy same test
  refine ⟨hn,generates_quadratic hr,R,hR,?_⟩
  intro k hk h hh
  have eq : leading (response D) k h = (2 * shearCoeff (response D)) • einstein k h :=
    funext fun i => funext fun j =>
      Reciprocity.only_einstein_of_reciprocal hw hr k h hh i j
  rw [← eq]
  exact estimate k hk h hh

/-- The smooth identity contact term fails these physical tests. -/
theorem excludes_contact (same : A19 p) (test : A19.metric D p) :
    ¬ Measured D (fun _ => ContinuousLinearMap.id ℝ Field) :=
  fun m => FieldCalibration.contact.2 (regular_of_measured same test m)

namespace Example

/-- The finite detector has a quadratic trace correction. It will have
a nonzero momentum imbalance even though its derivative is transverse. -/
def device (k : Vec) (h : Field) : Field := family 1 0 k h + tr h • h

theorem trace_frame {L : Frame} (hl : Wigner.IsFrame L) (h : Field) :
    tr (push L h) = tr h := by
  have col (p q) : ∑ i, sgn i * (L i p * L i q) = eta p q := by
    rw [eta_eq,← hl.eq,Wigner.frame_entry]
    simp [Fin.sum_univ_four,sgn]
  calc
    _ = ∑ a, ∑ b, ∑ i, sgn i * (L i a * L i b) * h a b := by
      simp only [tr,push_entry,Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp only [← Finset.sum_mul,col]; simp [eta,ite_mul,tr]

theorem device_frame {L : Frame} (hl : Wigner.IsFrame L) (k : Vec) (h : Field) :
    device (L *ᵥ k) (push L h) = push L (device k h) := by
  rw [device,device,family_frames 1 0 L hl,trace_frame hl,map_add,map_smul]

theorem device_change (k : Vec) (h : Field) (t : ℝ) :
    change device k h t = t • family 1 0 k h + t^2 • (tr h • h) := by
  have ht : tr (t • h) = t * tr h := by
    simp only [tr,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [change,device,ht,map_zero,map_smul,smul_zero,add_zero,sub_zero,smul_smul]
  rw [show t * tr h * t = t^2 * tr h by ring]

theorem small (k : Vec) (h : Field) (q : Field →L[ℝ] ℝ) (zero : q (family 1 0 k h) = 0) :
    QuadraticError (fun t => q (change device k h t)) := by
  refine ⟨|q (tr h • h)|,Eventually.of_forall fun t => ?_⟩
  change |q (change device k h t)| ≤ _
  rw [device_change,map_add,map_smul,map_smul,zero,smul_zero,zero_add,smul_eq_mul,
    abs_mul,abs_of_nonneg (sq_nonneg t),mul_comm]

def meter (x : ℝ) := Real.arctan x / Real.pi + 1/2

theorem binary (x : ℝ) : meter x ∈ Icc (0:ℝ) 1 := by
  have lo : -(1/2:ℝ) ≤ Real.arctan x / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.neg_pi_div_two_lt_arctan x]
  have hi : Real.arctan x / Real.pi ≤ (1/2:ℝ) := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.arctan_lt_pi_div_two x]
  unfold meter
  constructor <;> linarith

def readings : Tests := fun _ z ij =>
  meter (push z.1 (change device z.2.1 z.2.2.1 z.2.2.2) ij.1 ij.2)

theorem smooth : ContDiff ℝ 5 (Function.uncurry device) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ 5 (fun z : Vec × Field =>
    candidate 1 (-1) 0 (-0) 1 z.1 z.2 i j + tr z.2 * z.2 i j)
  unfold candidate ksq contract contract2 tr
  fun_prop

set_option maxHeartbeats 600000 in
theorem tests : A19 readings ∧ A19.metric device readings := by
  refine ⟨fun _ _ _ _ => rfl,?_,smooth.contDiffAt,fun _ _ _ => binary _,?_,?_,?_⟩
  · intro k
    have hd : DifferentiableAt ℝ (fun h : Field => (k,h)) 0 := by fun_prop
    have ds := smooth.differentiable (by norm_num) (k,0)
    change DifferentiableAt ℝ (Function.uncurry device ∘ fun h => (k,h)) 0
    exact ds.comp 0 hd
  · refine ⟨meter,?_,?_⟩
    · intro x y e
      unfold meter at e
      exact Real.arctan_injective ((div_left_inj' Real.pi_pos.ne').mp (add_right_cancel e))
    · intro L hl k h
      filter_upwards with t i j
      refine ⟨rfl,?_⟩
      have eq : change device (L *ᵥ k) (push L h) t = push L (change device k h t) := by
        rw [change,change,map_sub,← map_smul,device_frame hl]
        have base := device_frame hl k 0
        rw [map_zero] at base
        rw [base]
      rw [eq]
      rfl
  · intro k h hh i j
    apply small
    exact sub_eq_zero.mpr (Reciprocity.candidate_symm 1 (-1) 0 (-0) 1 k hh i j)
  · intro k h hh j
    exact small k h _ ((conserved_iff 1 (-1) 0 (-0) 1).mpr ⟨rfl,rfl,rfl⟩ k h hh j)

theorem recovered : response device = family 1 0 := by
  refine (identifies tests.2 ?_).symm
  intro k h
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have lim : Tendsto (fun t : ℝ => family 1 0 k h + t • (tr h • h))
      (𝓝[>] 0) (𝓝 (family 1 0 k h)) := by
    simpa using (tendsto_const_nhds (x := family 1 0 k h)).add
      (ht.smul (tendsto_const_nhds (x := tr h • h)))
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  rw [device_change,smul_add,inv_smul_smul₀ hp.ne',smul_smul t⁻¹ (t^2),
    show t⁻¹ * t^2 = t by field_simp]

/-- The shear signal survives at first order. A distinct trace probe
has a nonzero imbalance at every nonzero drive, of precisely order two. -/
theorem finite_imbalance :
    Regular (response device) ∧ response device spatial tH12 1 2 = 1 ∧
    ∀ t : ℝ, divergence time (change device time eta t) 0 = 4 * t^2 := by
  refine ⟨regular_metric_response tests.1 tests.2,?_,?_⟩
  · have he : family 1 0 spatial tH12 = tH12 := by
      simpa [profile] using Examples.shear (fun _ => 1) 1
    rw [recovered,he]
    rfl
  · intro t
    have he : flux time 0 (family 1 0 time eta) = 0 :=
      (conserved_iff 1 (-1) 0 (-0) 1).mpr ⟨rfl,rfl,rfl⟩ time eta Reciprocity.eta_symm 0
    have val : flux time 0 eta = 1 := by
      change divergence time eta 0 = 1
      norm_num [divergence,time,plane,eta,sgn,Fin.sum_univ_four]
    have total : tr eta = 4 := by norm_num [tr,eta,sgn_0,sgn_1,sgn_2,sgn_3,Fin.sum_univ_four]
    change flux time 0 (change device time eta t) = _
    rw [device_change,map_add,map_smul,map_smul,map_smul,he,val,total]
    simp only [smul_eq_mul]
    ring

end Example

end MetricReadings
end
end FromAxioms
