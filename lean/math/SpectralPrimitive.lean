import Mathlib
import math.Irreducible

/-!
# A positive-frequency coefficient cannot vanish on an open interval

Integrate once in complex time. The primitive is Lipschitz on the
closed upper half-plane with a bound independent of energy. This lets
us differentiate at the real edge without imposing a first moment.
-/
namespace Theory.SpectralPrimitive
noncomputable section
open Set Filter Topology MeasureTheory Complex

def upper := {z : ℂ | 0 ≤ z.im}
def inside := {z : ℂ | 0 < z.im}
theorem subset : inside ⊆ upper := fun z h => (show 0 < z.im from h).le
def wave (E : ℝ) (z : ℂ) := exp (I * E * z)
def prim (E : ℝ) (z : ℂ) := if E = 0 then z else (wave E z - 1) / (I*E)

theorem derivative (E : ℝ) (z : ℂ) : HasDerivAt (prim E) (wave E z) z := by
  unfold prim
  by_cases h : E = 0
  · subst E
    simpa [wave] using hasDerivAt_id' z
  · have he : I * E ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast h)
    have d := ((((hasDerivAt_id' z).const_mul (I * E)).cexp).sub_const 1).div_const (I * E)
    simpa [wave,h,mul_div_cancel_right₀ _ he] using d

theorem unit {z : ℂ} (hz : z ∈ upper) {E : ℝ} (hE : 0 ≤ E) : ‖wave E z‖ ≤ 1 := by
  rw [wave, norm_exp,Real.exp_le_one_iff]
  change 0 ≤ z.im at hz
  simpa using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hE) hz

theorem lip {z w : ℂ} (hz : z ∈ upper) (hw : w ∈ upper) {E : ℝ} (hE : 0 ≤ E) :
    ‖prim E w - prim E z‖ ≤ ‖w-z‖ := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (derivative E x).differentiableAt)
    (fun x hx => by rw [(derivative E x).deriv]; exact unit hx hE)
    (show Convex ℝ upper from convex_halfSpace_ge imLm.isLinear 0) hz hw
  exact h.trans_eq (one_mul _)

variable {P : Type*} [MeasurableSpace P] {μ : Measure P} {E : P → ℝ} {f : P → ℂ}

def primitive (μ : Measure P) (E : P → ℝ) (f : P → ℂ) (z : ℂ) :=
  ∫ p, f p * prim (E p) z ∂μ
def value (μ : Measure P) (E : P → ℝ) (f : P → ℂ) (z : ℂ) :=
  ∫ p, f p * wave (E p) z ∂μ

theorem finite (hf : Integrable f μ) (he : Measurable E) (pos : ∀ᵐ p ∂μ, 0 ≤ E p)
    {z : ℂ} (hz : z ∈ upper) : Integrable (fun p => f p * prim (E p) z) μ := by
  apply (hf.norm.mul_const ‖z‖).mono'
  · apply hf.aestronglyMeasurable.mul
    apply Measurable.aestronglyMeasurable
    unfold prim wave
    exact Measurable.ite (he (measurableSet_singleton _)) measurable_const (by fun_prop)
  filter_upwards [pos] with p hp
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h0 : prim (E p) 0 = 0 := by simp [prim,wave]
  simpa [h0] using lip (show (0:ℂ) ∈ upper from (le_refl (0:ℝ))) hz hp

theorem boundary_derivative (hf : Integrable f μ) (he : Measurable E)
    (pos : ∀ᵐ p ∂μ, 0 ≤ E p) {z : ℂ} (hz : z ∈ upper) :
    HasDerivWithinAt (primitive μ E f) (value μ E f z) upper z := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let g := fun (w : ℂ) (p : P) => f p * slope (prim (E p)) z w
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (l := 𝓝[upper \ {z}] z) (F := g) (f := fun p => f p * wave (E p) z)
    (fun p => ‖f p‖) (by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have e : g w = fun p => (f p * prim (E p) w - f p * prim (E p) z) / (w-z) := by
        ext p
        unfold g
        rw [slope_def_field,mul_div_assoc',mul_sub]
      rw [e]
      exact ((finite hf he pos hw.1).sub (finite hf he pos hz)).div_const _ |>.aestronglyMeasurable)
    (by
      filter_upwards [self_mem_nhdsWithin] with w hw
      filter_upwards [pos] with p hp
      unfold g
      rw [norm_mul,slope_def_field,norm_div]
      exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (norm_sub_pos_iff.mpr hw.2)).mpr
        (lip hz hw.1 hp))) hf.norm (by
      filter_upwards with p
      exact tendsto_const_nhds.mul ((hasDerivWithinAt_iff_tendsto_slope.mp
        ((derivative (E p) z).hasDerivWithinAt))))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [slope_def_field,primitive,primitive, ← integral_sub (finite hf he pos hw.1)
    (finite hf he pos hz), ← integral_div]
  apply integral_congr_ae
  filter_upwards with p
  unfold g
  rw [slope_def_field,mul_div_assoc',mul_sub]


theorem real_derivative {F V : ℂ → ℂ}
    (h : ∀ z ∈ upper, HasDerivWithinAt F (V z) upper z) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F s) (V t) t := by
  have d : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 t := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := t))
  have he := (h t (by simp [upper])).comp_hasDerivAt t d
    (Eventually.of_forall fun x => by simp [upper])
  rwa [mul_one] at he

theorem edge {F V : ℂ → ℂ} (hf : ∀ z ∈ upper, HasDerivWithinAt F (V z) upper z)
    (h₀ : F 0 = 0) (hv : ∀ᶠ t : ℝ in 𝓝 0, V t = 0) : ∀ t : ℝ, V t = 0 := by
  obtain ⟨r,hr,small⟩ := Metric.eventually_nhds_iff.mp hv
  have flat (t : ℝ) (ht : dist t 0 < r) : F t = 0 := by
    have d := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun x : ℝ => F x)
      (fun x _ => (real_derivative hf x).differentiableAt)
      (fun x hx => by rw [(real_derivative hf x).deriv,small hx,norm_zero])
      (convex_ball (0:ℝ) r) (Metric.mem_ball_self hr) (Metric.mem_ball.mpr ht)
    simpa [h₀] using d
  classical
  let g := fun z => if z ∈ upper then F z else 0
  have lower (z : ℂ) (hz : z.im < 0) : g =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds hz)] with w hw
    exact ite_eq_right (not_le.mpr hw)
  have ho : IsOpen inside := isOpen_lt continuous_const continuous_im
  let U := Metric.ball (0:ℂ) r ∪ inside
  have hg : AnalyticOnNhd ℂ g U := by
    apply DifferentiableOn.analyticOnNhd _ (Metric.isOpen_ball.union ho)
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    rcases lt_trichotomy z.im 0 with hn|he|hp
    · exact ((hasDerivAt_const z (0:ℂ)).congr_of_eventuallyEq (lower z hn)).differentiableAt
    · have eq : (z.re:ℂ) = z := by simpa [he] using re_add_im z
      have h : dist z.re 0 < r := by
        have hm := hz.resolve_right (not_lt.mpr he.le)
        rw [Metric.mem_ball,dist_zero_right,← eq,Complex.norm_real] at hm
        rwa [dist_zero_right]
      have h1 : F z = 0 := eq ▸ flat z.re h
      have h2 : V z = 0 := eq ▸ small h
      have hu : z ∈ upper := he.ge
      have d : HasDerivWithinAt g 0 upper z := by
        rw [← h2]
        exact (hf z hu).congr (fun w hw => ite_eq_left hw) (ite_eq_left hu)
      have e : HasDerivWithinAt g 0 upperᶜ z :=
        (hasDerivAt_const z (0:ℂ)).hasDerivWithinAt.congr
          (fun w hw => ite_eq_right hw) ((ite_eq_left hu).trans h1)
      exact ((d.union e).hasDerivAt (by simp)).differentiableAt
    · have hu : z ∈ upper := hp.le
      have d := (hf z hu).congr (f₁ := g) (fun w hw => ite_eq_left hw) (ite_eq_left hu)
      exact (d.hasDerivAt (mem_of_superset (ho.mem_nhds (show z ∈ inside from hp)) subset)).differentiableAt
  let p : ℂ := ((r/2:ℝ):ℂ) * I
  have pn : p.im = r/2 := by simp [p]
  have pb : ‖p‖ < r := by
    simpa [p,abs_of_pos hr] using half_lt_self hr
  have hc : IsPreconnected U :=
    IsPreconnected.union p (by simpa using pb) (show 0 < p.im by rw [pn]; positivity)
      (convex_ball (0:ℂ) r).isPreconnected
      (convex_halfSpace_gt imLm.isLinear 0).isPreconnected
  have zg : EqOn g (fun _ => 0) U := hg.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hc (Or.inl (by simpa using pb : -p ∈ Metric.ball (0:ℂ) r))
      (lower (-p) (by rw [neg_im,pn]; linarith))
  have zero (t : ℝ) : F t = 0 := by
    have h : Tendsto (fun u : ℝ => (t:ℂ) + u * I) (𝓝[>] 0) (𝓝 (t:ℂ)) := by
      have hc : Continuous (fun u : ℝ => (t:ℂ) + u * I) := by fun_prop
      simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    have he : ∀ᶠ u : ℝ in 𝓝[>] 0, (t:ℂ) + u * I ∈ inside := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      simpa [inside] using (show 0 < u from hu)
    have hb := (hf t (by simp [upper])).continuousWithinAt.tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨h,he.mono (fun _ hu => subset hu)⟩)
    apply tendsto_nhds_unique hb
    refine tendsto_const_nhds.congr' (he.mono ?_)
    intro u hu
    exact (zg (Or.inr hu)).symm.trans (ite_eq_left (subset hu))
  intro t
  exact (real_derivative hf t).unique
    ((hasDerivAt_const t (0:ℂ)).congr_of_eventuallyEq (Eventually.of_forall zero))

theorem continuation (hf : Integrable f μ) (he : Measurable E)
    (pos : ∀ᵐ p ∂μ, 0 ≤ E p) (vanish : ∀ᶠ t : ℝ in 𝓝 0, value μ E f t = 0) :
    ∀ t : ℝ, value μ E f t = 0 := by
  apply edge (fun _ hz => boundary_derivative hf he pos hz) _ vanish
  simp [primitive,prim,wave]

end
end Theory.SpectralPrimitive
