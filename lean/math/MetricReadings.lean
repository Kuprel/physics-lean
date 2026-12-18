import math.FieldCalibration
import math.WeakExamples

/-!
# The weak metric operator from finite measurements

Vary the drive at fixed momentum and subtract the undriven reading.
The detector need not be linear. Its first variation is a linear operator
and joint smoothness gives the four momentum derivatives needed for
the low energy estimate. The separate spectral test enters only afterwards.
-/
namespace Theory
noncomputable section
open WeakField VariationalResponse Forces Matrix Filter Topology Set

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

namespace MetricReadings

variable {D : Device} {p : Tests} {K : Symbol}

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

/-- Smoothness at the zero drive and zero momentum suffices for the
zero-momentum derivative. Only other momenta need a separate drive test. -/
theorem all_drives (zero : ContDiffAt ℝ 5 (Function.uncurry D) (0,0))
    (other : ∀ k, k ≠ 0 → DifferentiableAt ℝ (D k) 0) :
    ∀ k, DifferentiableAt ℝ (D k) 0 := by
  intro k
  by_cases hk : k = 0
  · subst k
    have hd : DifferentiableAt ℝ (fun h : Field => ((0:Vec),h)) 0 := by fun_prop
    change DifferentiableAt ℝ (Function.uncurry D ∘ fun h => ((0:Vec),h)) 0
    exact (zero.differentiableAt (by norm_num)).comp 0 hd
  exact other k hk

theorem measured_of_drive (drive : ∀ k, DifferentiableAt ℝ (D k) 0) :
    Measured D (response D) := by
  intro k h
  simpa only [zero_add,change,response] using
    ((drive k).hasFDerivAt.hasLineDerivAt h).tendsto_slope_zero_right

theorem Measured.unique {K' : Symbol} (m : Measured D K) (m' : Measured D K') :
    K = K' := by
  funext k
  exact ContinuousLinearMap.ext fun h => tendsto_nhds_unique (m k h) (m' k h)

theorem response_smooth (smooth : ContDiffAt ℝ 5 (Function.uncurry D) (0,0)) :
    ContDiffAt ℝ 4 (response D) 0 :=
  ContDiffAt.fderiv (f := D) (g := fun _ => 0) smooth contDiffAt_const le_rfl

theorem Measured.covariant (m : Measured D K)
    (eq : ∀ L : Frame, Wigner.IsFrame L → ∀ k h, ∀ᶠ t in 𝓝[>] (0:ℝ),
      change D (L *ᵥ k) (push L h) t = push L (change D k h t)) :
    Covariant K := by
  intro L hl k h
  refine tendsto_nhds_unique_of_eventuallyEq (m _ _)
    (((push L).continuous.tendsto _).comp (m k h)) ?_
  filter_upwards [eq L hl k h] with t ht
  simp only [Function.comp_apply,ht,map_smul]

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
theorem recovered : response device = family 1 0 := by
  have drive (k : Vec) : DifferentiableAt ℝ (device k) 0 := by
    have hd : DifferentiableAt ℝ (fun h : Field => (k,h)) 0 := by fun_prop
    exact (smooth.differentiable (by norm_num) (k,0)).comp 0 hd
  refine (measured_of_drive drive).unique ?_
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

theorem trace_imbalance (t : ℝ) :
    divergence time (change device time eta t) 0 = 4 * t^2 := by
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
end Theory
