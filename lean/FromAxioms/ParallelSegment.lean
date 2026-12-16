import FromAxioms.NormalMetric

/-!
# Transport along a side whose starting point varies

The two parameters are a displacement of the start and elapsed time
along the segment. Solve the augmented ODE with clock velocity (0,1).
A local sup norm estimate controls the error from a polynomial trial
solution, without requiring smooth dependence of the ODE on parameters.
-/

namespace FromAxioms.NormalCoordinates
noncomputable section
open Filter Topology Asymptotics Metric Set
open scoped ContDiff
abbrev Plane := ℝ × ℝ
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

def Solves (a F : Plane → A) :=
  ∀ᶠ z in 𝓝 (0:Plane), F (z.1,0) = 1 ∧
    HasDerivAt (fun t => F (z.1,t)) (-(a z * F z)) z.2

theorem vertical {P : Plane → Prop} (hp : ∀ᶠ z in 𝓝 (0:Plane), P z) :
    ∀ᶠ z in 𝓝 (0:Plane), ∀ t ∈ closedBall (0:ℝ) ‖z‖, P (z.1,t) := by
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp hp
  filter_upwards [ball_mem_nhds (0:Plane) hδ] with z hz
  intro t ht
  apply hh
  rw [mem_ball,dist_zero_right] at hz
  rw [mem_closedBall,dist_zero_right] at ht
  rw [dist_zero_right,Prod.norm_def]
  exact (max_le (le_max_left _ _) ht).trans_lt hz

theorem exists_solution [CompleteSpace A] {a : Plane → A} (ha : ContDiffAt ℝ 1 a 0) :
    ∃ F, Solves a F := by
  let f (y : Plane × A) : Plane × A := ((0,1),-(a y.1 * y.2))
  have hd : ContDiffAt ℝ 1 f (0,1) :=
    contDiffAt_const.prodMk ((ContDiffAt.comp (0,1) (f := (Prod.fst : Plane × A → Plane)) ha contDiffAt_fst).mul contDiffAt_snd).neg
  obtain ⟨flow,hflow⟩ := hd.exists_eventually_eq_hasDerivAt 0
  let initial (s : ℝ) : Plane × A := ((s,0),1)
  let curve (s : ℝ) := flow (initial s)
  let F (z : Plane) := (curve z.1 z.2).2
  have ht : Tendsto (fun z : Plane => (initial z.1,z.2)) (𝓝 0) (𝓝 (0,1) ×ˢ 𝓝 0) := by
    rw [← nhds_prod_eq]
    exact (show Continuous (fun z : Plane => (initial z.1,z.2)) by unfold initial;fun_prop).continuousAt
  refine ⟨F,?_⟩
  filter_upwards [vertical (ht.eventually hflow)] with z hz
  have hmem : z.2 ∈ closedBall (0:ℝ) ‖z‖ := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def]
    exact le_max_right _ _
  have hh : curve z.1 0 = initial z.1 := (hz _ hmem).1
  have he : (curve z.1 z.2).1 = z := by
    let r (t : ℝ) := (curve z.1 t).1 - (z.1,t)
    have dr (t : ℝ) (h : t ∈ closedBall (0:ℝ) ‖z‖) : HasDerivAt r 0 t := by
      have dg : HasDerivAt (fun b => (curve z.1 b).1) ((0,1) : Plane) t :=
        (ContinuousLinearMap.fst ℝ Plane A).hasFDerivAt.comp_hasDerivAt t (hz t h).2
      have dw := dg.sub ((hasDerivAt_const t z.1).prodMk (hasDerivAt_id' t))
      rw [sub_self] at dw
      exact dw
    have er := (convex_closedBall (0:ℝ) ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ => (0:Plane)) (C := 0) (fun t h => (dr t h).hasDerivWithinAt)
      (fun _ _ => (norm_zero).le) (mem_closedBall_self (norm_nonneg _)) hmem
    simpa [r,hh,initial,sub_eq_zero] using er
  refine ⟨congrArg Prod.snd hh,?_⟩
  have der : HasDerivAt (fun t => F (z.1,t)) (-(a (curve z.1 z.2).1 * F z)) z.2 :=
    (ContinuousLinearMap.snd ℝ Plane A).hasFDerivAt.comp_hasDerivAt _ (hz _ hmem).2
  rwa [he] at der


/-- A forcing term of order two in the position and elapsed time
contributes only a cubic error after transport. -/
theorem cubic_error {a R b : Plane → A} (ha : ContinuousAt a 0)
    (hr : ∀ᶠ z in 𝓝 (0:Plane), R (z.1,0) = 0 ∧
      HasDerivAt (fun t => R (z.1,t)) (b z - a z * R z) z.2)
    (hb : b =O[𝓝 0] (fun z : Plane => ‖z‖^2)) :
    R =O[𝓝 0] (fun z : Plane => ‖z‖^3) := by
  obtain ⟨C,hC,hb'⟩ := hb.exists_pos
  let K := ‖a 0‖ + 1
  have hk : 0 < K := by unfold K;positivity
  have hu : ∀ᶠ z in 𝓝 (0:Plane), ‖a z‖ < K :=
    ha.norm.eventually (gt_mem_nhds (lt_add_one _))
  have hw : ∀ᶠ z in 𝓝 (0:Plane), K * ‖z‖ < 1/2 :=
    (show ContinuousAt (fun z : Plane => K * ‖z‖) 0 by fun_prop).eventually
      (gt_mem_nhds (by norm_num))
  refine IsBigO.of_bound (2*C) ?_
  filter_upwards [vertical (hr.and (hu.and hb'.bound)),hw] with z hz ht
  let S := closedBall (0:ℝ) ‖z‖
  have h₀ : 0 ∈ S := mem_closedBall_self (norm_nonneg _)
  have h₂ : z.2 ∈ S := by
    simp only [S,mem_closedBall,dist_zero_right,Prod.norm_def]
    exact le_max_right _ _
  have hcont : ContinuousOn (fun t => ‖R (z.1,t)‖) S :=
    fun t h => (hz t h).1.2.continuousAt.norm.continuousWithinAt
  obtain ⟨s,hs,hmax⟩ := (isCompact_closedBall (0:ℝ) ‖z‖).exists_isMaxOn ⟨0,h₀⟩ hcont
  let M := ‖R (z.1,s)‖
  have est (t) (h : t ∈ S) : ‖b (z.1,t) - a (z.1,t) * R (z.1,t)‖ ≤ C * ‖z‖^2 + K*M := by
    have hle : ‖(z.1,t)‖ ≤ ‖z‖ := by
      rw [Prod.norm_def]
      exact max_le (le_max_left _ _) (by simpa [S] using h)
    apply (norm_sub_le _ _).trans
    apply add_le_add
    · apply (hz t h).2.2.trans
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      gcongr
    · exact (norm_mul_le _ _).trans (mul_le_mul (hz t h).2.1.le (hmax h) (norm_nonneg _) hk.le)
  have he := (convex_closedBall (0:ℝ) ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => R (z.1,t)) (f' := fun t => b (z.1,t) - a (z.1,t) * R (z.1,t))
    (fun t h => (hz t h).1.2.hasDerivWithinAt) est h₀ hs
  rw [(hz 0 h₀).1.1,sub_zero,sub_zero] at he
  have hs' : ‖s‖ ≤ ‖z‖ := by simpa [S] using hs
  have hm : 0 ≤ M := norm_nonneg _
  have hi : M ≤ (C * ‖z‖^2 + K*M) * ‖z‖ :=
    he.trans (mul_le_mul_of_nonneg_left hs' (by positivity))
  refine le_trans (show ‖R z‖ ≤ M from hmax h₂) ?_
  rw [Real.norm_of_nonneg (by positivity)]
  linarith [mul_le_mul_of_nonneg_right ht.le hm]


end
end FromAxioms.NormalCoordinates

/-! ## Second order approximation for noncommuting transport coefficients -/

namespace FromAxioms.NormalCoordinates
noncomputable section
open Filter Topology Asymptotics Metric Set
open scoped ContDiff
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

variable {a F : Plane → A}

def firstAxis : Plane := (1,0)
def secondAxis : Plane := (0,1)
def startJet (a : Plane → A) := fderiv ℝ a 0 firstAxis
def timeJet (a : Plane → A) := a 0 * a 0 - fderiv ℝ a 0 secondAxis

def trial (a : Plane → A) (z : Plane) :=
  1 - z.2 • a 0 - (z.1*z.2) • startJet a + (z.2^2/2) • timeJet a

def trialRate (a : Plane → A) (z : Plane) :=
  -a 0 - z.1 • startJet a + z.2 • timeJet a

theorem trial_rate (a : Plane → A) (z : Plane) :
    HasDerivAt (fun t => trial a (z.1,t)) (trialRate a z) z.2 := by
  have hq : HasDerivAt (fun t : ℝ => t^2/2) z.2 z.2 := by
    simpa using ((hasDerivAt_id' z.2).pow 2).div_const 2
  have hm : HasDerivAt (fun t : ℝ => z.1*t) z.1 z.2 := by
    simpa using (hasDerivAt_id' z.2).const_mul z.1
  simpa only [zero_sub] using!
    (((hasDerivAt_const z.2 (1:A)).sub (along (a 0) z.2)).sub
      (hm.smul_const (startJet a))).add (hq.smul_const (timeJet a))

def residual (a : Plane → A) (z : Plane) := -(a z * trial a z) - trialRate a z

theorem residual_smooth (ha : ContDiffAt ℝ 2 a 0) : ContDiffAt ℝ 2 (residual a) 0 := by
  unfold residual trial trialRate
  fun_prop

theorem residual_linear (ha : ContDiffAt ℝ 2 a 0) : fderiv ℝ (residual a) 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro z
  have hs := along z.1 0
  have ht := along z.2 0
  have h₁ : HasDerivAt (fun t : ℝ => trial a (t • z)) (-(z.2 • a 0)) 0 := by
    have h := (((hasDerivAt_const (0:ℝ) (1:A)).sub (ht.smul_const (a 0))).sub
      ((hs.fun_mul ht).smul_const (startJet a))).add
        (((ht.pow 2).div_const 2).smul_const (timeJet a))
    simpa using! h
  have h₂ : HasDerivAt (fun t : ℝ => trialRate a (t • z))
      (-(z.1 • startJet a) + z.2 • timeJet a) 0 := by
    simpa using! ((hasDerivAt_const (0:ℝ) (-a 0)).sub (hs.smul_const (startJet a))).add
      (ht.smul_const (timeJet a))
  have h₃ := ((ray_zero (ha.differentiableAt (by decide)) z).fun_mul h₁).neg.sub h₂
  have he := (ray_zero ((residual_smooth ha).differentiableAt (by decide)) z).unique h₃
  have hd : fderiv ℝ a 0 z = z.1 • startJet a + z.2 • fderiv ℝ a 0 secondAxis := by
    unfold startJet
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp [firstAxis,secondAxis]
  have h₀ : trial a 0 = 1 := by simp [trial]
  rw [he,zero_smul,h₀,mul_one,hd,mul_neg,mul_smul_comm,zero_apply,timeJet,smul_sub]
  abel


theorem Solves.uniform (hf : Solves a F) (ha : ContDiffAt ℝ 2 a 0) :
    (fun z => F z - trial a z) =O[𝓝 0] (fun z => ‖z‖^3) := by
  apply cubic_error (b := residual a) ha.continuousAt
  · filter_upwards [hf] with z hz
    refine ⟨by simp [hz.1,trial],?_⟩
    have he : residual a z - a z * (F z - trial a z) = -(a z * F z) - trialRate a z := by
      rw [residual,mul_sub]
      abel
    rw [he]
    exact hz.2.sub (trial_rate a z)
  · have h₀ : residual a 0 = 0 := by simp [residual,trial,trialRate]
    simpa only [h₀,residual_linear ha,zero_apply,sub_zero] using quadratic (residual_smooth ha)

/-- Expansion in operator norm of a transport starting at the identity. -/
def Expansion (f : ℝ → A) (x y : A) :=
  (fun t => f t - (1 + t • x + t^2 • y)) =O[𝓝 0] (fun t : ℝ => ‖t‖^3)

theorem Solves.endpoint (hf : Solves a F) (ha : ContDiffAt ℝ 2 a 0) :
    Expansion (fun t => F (t,t)) (-a 0) ((1/2:ℝ) • timeJet a - startJet a) := by
  have he (t : ℝ) : trial a (t,t) =
      1 + t • (-a 0) + t^2 • ((1/2:ℝ) • timeJet a - startJet a) := by
    unfold trial
    module
  have ht : Tendsto (fun t : ℝ => (t,t)) (𝓝 0) (𝓝 (0:Plane)) :=
    (continuous_id.prodMk continuous_id).continuousAt
  unfold Expansion
  simpa only [Function.comp_def,Prod.norm_def,max_self,he] using (hf.uniform ha).comp_tendsto ht


end
end FromAxioms.NormalCoordinates
