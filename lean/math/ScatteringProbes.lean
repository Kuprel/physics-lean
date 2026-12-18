import math.InternalResponse
import math.ExternalFactorization

/-!
# Testing a scattering equation by small perturbations

Control both the response to a change of the internal field and the
crossing of each external mass shell. Independent perturbations determine
the two inverses. A measured first variation then follows from limits
of the driven equations.
-/

namespace Theory.ScatteringReadings
noncomputable section
open Filter Topology Metric
open scoped NNReal

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Z]

/-- Small probes see every nonzero perturbation with a common sensitivity.
Each target needs only one direction that cuts the error at least in half. -/
structure Stable (test : ℝ → Y → Z) : Prop where
  lower : ∃ K : ℝ≥0, ∀ x, ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖x‖ ≤ K * ‖test h x‖
  correct : ∀ w, ∃ x, ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖w - test h x‖ ≤ ‖w‖ / 2

/-- A one-step improvement gives arbitrary accuracy. The sensitivity
bound makes the limiting linear range closed, hence all of the target. -/
theorem Stable.bijective {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 Y] [NormedSpace 𝕜 Z] [CompleteSpace Y]
    {test : ℝ → Y → Z} (s : Stable test) (T : Y →L[𝕜] Z)
    (limit : ∀ x, Tendsto (fun h => test h x) (𝓝[>] 0) (𝓝 (T x))) :
    Function.Bijective T := by
  obtain ⟨K,hK⟩ := s.lower
  have bound : AntilipschitzWith K T := AddMonoidHomClass.antilipschitz_of_bound T
    fun x => ge_of_tendsto ((limit x).norm.const_mul (K:ℝ)) (hK x)
  have closed := bound.isClosed_range T.uniformContinuous
  refine ⟨bound.injective, fun w => ?_⟩
  change w ∈ Set.range T
  by_contra hw
  have ne : (Set.range T).Nonempty := ⟨_,0,rfl⟩
  have pos := (closed.notMem_iff_infDist_pos ne).mp hw
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := (infDist_lt_iff ne).mp (show infDist w (Set.range T) <
    2 * infDist w (Set.range T) by linarith)
  obtain ⟨y,hy⟩ := s.correct (w - T x)
  have hi : ‖w - T x - T y‖ ≤ ‖w - T x‖ / 2 :=
    le_of_tendsto (tendsto_const_nhds.sub (limit y)).norm hy
  have lo := infDist_le_dist_of_mem (x := w) (s := Set.range T) ⟨x+y,rfl⟩
  rw [dist_eq_norm, map_add, ← sub_sub] at lo
  rw [dist_eq_norm] at hx
  linarith

end
end Theory.ScatteringReadings

namespace Theory.ScatteringReadings
noncomputable section
open Filter Topology Metric

/-- Two local derivatives suffice for the regularized external operator.
There is no power series assumption on the kinetic equation. -/
theorem second {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → Y}
    (h : ContDiffAt ℝ 2 f 0) : DifferentiableAt ℝ (dslope f 0) 0 := by
  obtain ⟨r,hr,near⟩ := Metric.eventually_nhds_iff.mp (h.eventually (by norm_num))
  have onBall : ContDiffOn ℝ (↑(2:ℕ)) f (ball 0 r) := by
    intro t ht
    exact (near ht).contDiffWithinAt
  have lim := taylor_tendsto (convex_ball (0:ℝ) r) (mem_ball_self hr) onBall
  rw [nhdsWithin_eq_nhds.mpr (ball_mem_nhds _ hr)] at lim
  let b := (2:ℝ)⁻¹ • iteratedDerivWithin 2 f (ball 0 r) 0
  suffices HasDerivAt (dslope f 0) b 0 from this.differentiableAt
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  rw [← tendsto_sub_nhds_zero_iff]
  apply (lim.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  have one : iteratedDerivWithin 1 f (ball 0 r) 0 = deriv f 0 := by
    rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds (ball_mem_nhds _ hr)]
  rw [zero_add, dslope_of_ne _ hn, slope_def_module, dslope_same]
  norm_num [taylorWithinEval_succ, one, b, Nat.factorial]
  simp only [smul_sub, smul_add, smul_smul]
  rw [show (t ^ 2)⁻¹ * t = t⁻¹ by field_simp,
    show (t ^ 2)⁻¹ * ((1:ℝ) / 2 * t ^ 2) = 1 / 2 by field_simp]
  module

end
end Theory.ScatteringReadings

namespace Theory.ScatteringReadings
noncomputable section
open SoftShell Forces QEDScattering Emission TreePoles Filter Topology
section Internal
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

def kick (F : E × Y → Y) (a : E) (y : Y) (h : ℝ) (v : Y) : Y :=
  h⁻¹ • F (a,y + h • v)

/-- The internal equation can be nonlinear. The probe is taken with
all external inputs fixed at the point of the hard experiment. -/
theorem internal {F : E × Y → Y} {a : E} {y : Y} (base : F (a,y) = 0)
    (smooth : ContDiffAt ℝ 2 F (a,y)) (test : Stable (kick F a y)) :
    Internal F a y := by
  let T := fderiv ℝ F (a,y) ∘L ContinuousLinearMap.inr ℝ E Y
  have bij : Function.Bijective T := by
    apply test.bijective T
    intro v
    have hv : HasDerivAt (fun h : ℝ => (a,y + h • v)) (0,v) 0 := by
      simpa using! (hasDerivAt_const (0:ℝ) a).prodMk
        (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y)
    have hd := (smooth.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hv (by simp)
    simpa [kick, base, T] using hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  exact ⟨base,smooth,ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr bij.1)
    (LinearMap.range_eq_top.mpr bij.2),rfl⟩

end Internal
section External
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {D : Four → Op X} {P : Op X} {p v : Four} {u : X}

def sweep (D : Four → Op X) (P : Op X) (v : Four) (h : ℝ) (x : X) :=
  h⁻¹ • P (D (h • v) x) + (1 - P) (D 0 x)

/-- Only the projected component needs a frequency sweep. The
complement uses an unshifted test, even at a singular hard point. -/
theorem crossing (shell : Shell D P p u) (test : Stable (sweep D P v)) :
    IsUnit (P * fderiv ℝ D 0 v + (1 - P) * D 0) := by
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  apply test.bijective
  intro x
  have hv : HasDerivAt (fun h : ℝ => h • v) v 0 := by
    simpa using! (hasDerivAt_id' (0:ℝ)).smul_const v
  have hd := projected (U := fun _ => x) shell (by simp) hv continuousAt_const
  exact (hd.mono_left (nhdsGT_le_nhdsNE _)).add tendsto_const_nhds

end External
end
end Theory.ScatteringReadings

namespace Theory.ScatteringReadings
noncomputable section
open SoftShell Forces QEDScattering Emission TreePoles Filter Topology

section External
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {p v : Four} {u : X} {c : ℂ} {e : V}

/-- Recover the motion from a measured residual. No differentiability
of the driven state is needed, even if the residual is nonlinear. -/
theorem recover (l : Leg X p v u c e) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (x : ℝ → X), x 0 = u →
      Tendsto (fun z : ℝ => z⁻¹ • l.D (t • v) (x z - u)) (𝓝[≠] 0) (𝓝 (l.J (t • v) e)) →
      HasDerivAt x (t⁻¹ • l.numerator t) 0 := by
  have ho : ∀ᶠ t in 𝓝 (0:ℝ), IsUnit (l.regular t) :=
    l.regular_diff.continuousAt.tendsto.eventually (Units.isOpen.mem_nhds l.unit_zero)
  filter_upwards [ho.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hp
  intro x h0 hx
  let R : Op X := t⁻¹ • (Ring.inverse (l.regular t) * l.scale t)
  have left : R * l.D (t • v) = 1 := by
    rw [show R = _ from rfl, smul_mul_assoc, mul_assoc, ← l.scaled, mul_smul_comm,
      inv_smul_smul₀ (show 0 < t from hp).ne', Ring.inverse_mul_cancel _ ht]
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply ((R.continuous.tendsto _).comp hx).congr'
  filter_upwards with z
  simp only [Function.comp_apply, zero_add, h0, ContinuousLinearMap.map_smul_of_tower,
    ← mul_apply_eq_comp, left, one_apply_eq_self]

end External
variable {ι : Type*} [Fintype ι] {X : ι → Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
  [∀ i, CompleteSpace (X i)] {u : ∀ i, X i} {j : ℕ} {e : V}

/-- The weak drive is tested directly on the field residual. The two
phase readings are combined into one complex number at each strength. -/
theorem observed (B : Process u j e) (x : ℝ → ℝ → ∀ i, X i) (read : ℝ → ℝ → ℂ)
    (cal : ∀ᶠ t in 𝓝[>] (0:ℝ), x t 0 = u ∧
      (∀ i, Tendsto (fun z : ℝ => z⁻¹ • B.operator t i (x t z i - u i))
        (𝓝[≠] 0) (𝓝 (B.drive t i))) ∧
      read t =ᶠ[𝓝 0] fun z => B.hard.read t (z,x t z)) :
    B.Observed (fun t => deriv (read t) 0) := by
  have hh := eventually_all.mpr (fun i => recover (B.leg i))
  filter_upwards [cal,hh,B.first_order.filter_mono nhdsWithin_le_nhds,
    B.hard.linearizes.filter_mono nhdsWithin_le_nhds] with t h ht hf hk
  let y := fun i => t⁻¹ • (B.leg i).numerator t
  have dx : HasDerivAt (x t) y 0 :=
    hasDerivAt_pi.mpr fun i => ht i _ (congrFun h.1 i) (h.2.1 i)
  have dr := hk.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id' _).prodMk dx) (by simp [h.1])
  refine (hf _).mpr ⟨y,?_,(dr.congr_of_eventuallyEq h.2.2).deriv⟩
  intro i
  have hd : HasDerivAt (fun z : ℝ => B.operator t i (x t z i - u i))
      (B.operator t i (y i)) 0 :=
    ((B.operator t i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_pi.mp dx i).sub_const (u i))
  refine tendsto_nhds_unique ?_ (h.2.1 i)
  simpa only [zero_add,h.1,sub_self,map_zero,sub_zero] using hd.tendsto_slope_zero

end
end Theory.ScatteringReadings
