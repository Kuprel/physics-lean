import Mathlib

/-!
# A positive-energy translation coefficient cannot vanish on an interval

A matrix element has a complex spectral weight on the nonnegative
energy axis. Only the total absolute weight has to be finite. Divide
by 1 + |p| and shift the frequency by one to get a primitive up to a
nonvanishing factor. The primitive is differentiable at the boundary
even if the original spectrum has infinite first moment.
-/
namespace FromAxioms.SpectralUniqueness
open MeasureTheory Filter Topology Complex Set
noncomputable section

def upper := {z : ℂ | 0 ≤ z.im}
def wave (p : ℝ) (z : ℂ) := Complex.exp ((I*p)*z)

structure Spectrum where
  μ : Measure ℝ
  support : ∀ᵐ p ∂μ, 0 ≤ p
  w : ℝ → ℂ
  finite : Integrable w μ

def value (S : Spectrum) (z : ℂ) := ∫ p, S.w p * wave p z ∂S.μ

theorem bound {p : ℝ} (hp : 0 ≤ p) {z : ℂ} (hz : z ∈ upper) : ‖wave p z‖ ≤ 1 := by
  change 0 ≤ z.im at hz
  rw [wave,Complex.norm_exp,Real.exp_le_one_iff]
  simp [mul_nonneg hp hz]

theorem dwave (p : ℝ) (z : ℂ) :
    HasDerivAt (wave p) (wave p z * (I*p)) z := by
  unfold wave
  simpa only [mul_one,id_eq] using
    ((hasDerivAt_id' z).const_mul (I*p)).cexp

theorem slope_bound {p : ℝ} (hp : 0 ≤ p) {x y : ℂ} (hx : x ∈ upper) (hy : y ∈ upper)
    (hne : y ≠ x) : ‖slope (wave p) x y‖ ≤ |p| := by
  have convex : Convex ℝ upper := convex_halfSpace_ge imLm.isLinear 0
  rw [slope_def_field,norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
  refine convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (dwave p z).hasDerivWithinAt) (fun z hz => ?_) hx hy
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (bound hp hz)

variable (S : Spectrum)

theorem integrable {x : ℂ} (hx : x ∈ upper) :
    Integrable (fun p => S.w p * wave p x) S.μ := by
  have hc : Continuous fun p => wave p x := by unfold wave; fun_prop
  refine S.finite.norm.mono' ?_ ?_
  · exact S.finite.aestronglyMeasurable.mul hc.aestronglyMeasurable
  filter_upwards [S.support] with p hp
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (bound hp hx)

theorem differentiable (moment : Integrable (fun p => ‖S.w p‖ * |p|) S.μ)
    {x : ℂ} (hx : x ∈ upper) :
    HasDerivWithinAt (value S) (∫ p, S.w p * (wave p x * (I*p)) ∂S.μ) upper x := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let F := fun y p => S.w p * slope (wave p) x y
  have h : Tendsto (fun y => ∫ p, F y p ∂S.μ) (𝓝[upper \ {x}] x)
      (𝓝 (∫ p, S.w p * (wave p x * (I*p)) ∂S.μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ moment ?_
    · refine Eventually.of_forall fun y => S.finite.aestronglyMeasurable.mul ?_
      have hc : Continuous fun p => slope (wave p) x y := by
        simp only [slope_def_field,wave,div_eq_mul_inv]
        fun_prop
      exact hc.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with y hy
      filter_upwards [S.support] with p hp
      dsimp only [F]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (slope_bound hp hx hy.1 hy.2) (norm_nonneg _)
    · exact ae_of_all _ fun p => ((hasDerivWithinAt_iff_tendsto_slope.mp
        ((dwave p x).hasDerivWithinAt (s := upper))).const_mul (S.w p))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [F,slope_def_field,value,div_eq_mul_inv,← mul_assoc,integral_mul_const,
    mul_sub,integral_sub (integrable S hy.1) (integrable S hx)]

section Boundary
variable (F : ℂ → ℂ)

def extend (z : ℂ) := if 0 ≤ z.im then F z else 0

private theorem real_derivative {x : ℝ} {d : ℂ}
    (hd : HasDerivWithinAt (F) d upper (x:ℂ))
    (h : ∀ᶠ t : ℝ in 𝓝 x, F t = 0) : d = 0 := by
  have hd' : HasDerivAt (F ∘ ofReal) (d*1) x :=
    hd.comp_hasDerivAt x (by simpa using (hasDerivAt_id' x).ofReal_comp)
      (Eventually.of_forall fun t => by simp [upper])
  rw [mul_one] at hd'
  exact hd'.unique ((hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq h)

private theorem across (reg : DifferentiableOn ℂ F upper) {x : ℝ} (h : ∀ᶠ t : ℝ in 𝓝 x, F t = 0) :
    HasDerivAt (extend F) 0 (x:ℂ) := by
  have hd := (reg (x:ℂ) (by simp [upper])).hasDerivWithinAt
  rw [real_derivative F hd h] at hd
  have top : HasDerivWithinAt (extend F) 0 upper (x:ℂ) :=
    hd.congr (fun y hy => if_pos hy) (by simp [extend])
  have bot : HasDerivWithinAt (extend F) 0 {z : ℂ | z.im < 0} (x:ℂ) :=
    (hasDerivAt_const _ (0:ℂ)).hasDerivWithinAt.congr (fun y hy => if_neg (not_le.mpr hy))
      (by simp [extend,h.self_of_nhds])
  have all := top.union bot
  have eq : upper ∪ {z : ℂ | z.im < 0} = univ := by
    ext z
    simp only [upper,mem_union,mem_ofPred_eq,mem_univ,iff_true]
    exact le_or_gt _ _
  rwa [eq,hasDerivWithinAt_univ] at all

/-- Uniqueness on the boundary of the positive-energy half plane. -/
theorem boundary_unique (reg : DifferentiableOn ℂ F upper) {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Ioo a b, F t = 0) (r : ℝ) : F r = 0 := by
  let top := {z : ℂ | 0 < z.im}
  let strip := {z : ℂ | a < z.re ∧ z.re < b}
  have ho : IsOpen (top ∪ strip) :=
    (isOpen_lt continuous_const continuous_im).union (isOpen_Ioo.preimage continuous_re)
  obtain ⟨t,ht,ht'⟩ := exists_between hab
  have hp : IsPreconnected (top ∪ strip) := by
    apply IsPreconnected.union (↑t + I) (by simp [top]) (by simp [strip,ht,ht'])
    · exact (convex_halfSpace_gt imLm.isLinear 0).isPreconnected
    · exact ((convex_halfSpace_gt reLm.isLinear a).inter
        (convex_halfSpace_lt reLm.isLinear b)).isPreconnected
  have hd : DifferentiableOn ℂ (extend F) (top ∪ strip) := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    rcases lt_trichotomy 0 z.im with hi|hi|hi
    · have hn : ∀ᶠ y : ℂ in 𝓝 z, 0 < y.im := continuous_im.continuousAt.eventually (lt_mem_nhds hi)
      have hd' := (reg z hi.le).hasDerivWithinAt.hasDerivAt
        (hn.mono fun _ hy => hy.le)
      exact (hd'.congr_of_eventuallyEq (hn.mono fun _ hy => if_pos hy.le)).differentiableAt
    · have hz' : z.re ∈ Ioo a b := hz.resolve_left (not_lt.mpr hi.ge)
      have eq : (z.re : ℂ) = z := by simpa [← hi] using re_add_im z
      rw [← eq]
      exact (across F reg ((isOpen_Ioo.eventually_mem hz').mono h)).differentiableAt
    · have hn : ∀ᶠ y : ℂ in 𝓝 z, y.im < 0 := continuous_im.continuousAt.eventually (gt_mem_nhds hi)
      exact ((hasDerivAt_const z (0:ℂ)).congr_of_eventuallyEq
        (hn.mono fun _ hy => if_neg (not_le.mpr hy))).differentiableAt
  have hzero : EqOn (extend F) (fun _ => 0) (top ∪ strip) := by
    apply (hd.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hp
      (z₀ := ↑t - I) (Or.inr (by simp [strip,ht,ht']))
    have hi : (↑t - I).im < 0 := by simp
    filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds hi)] with z hz
    exact if_neg (not_le.mpr hz)
  let f := fun t : ℝ => (r:ℂ) + t*I
  have htend : Tendsto f (𝓝[>] 0) (𝓝[upper] (r:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous f := by unfold f; fun_prop
      simpa [f] using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simpa [upper,f] using (le_of_lt (show 0 < y from hy))
  apply tendsto_nhds_unique ((reg (r:ℂ) (by simp [upper])).continuousWithinAt.tendsto.comp htend)
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hi : 0 < (f y).im := by simpa [f] using (show 0 < y from hy)
  simpa only [extend,if_pos hi.le,Function.comp_apply] using
    (hzero (show f y ∈ top ∪ strip from Or.inl hi)).symm

end Boundary

/-- Gain one finite moment without losing the zero-frequency contribution. -/
def smooth : Spectrum where
  μ := S.μ
  support := S.support
  w p := S.w p / ((1 + |p| : ℝ) : ℂ)
  finite := by
    have hc : Continuous fun p : ℝ => ((1 + |p| : ℝ) : ℂ) := by fun_prop
    refine S.finite.norm.mono' (S.finite.aemeasurable.div
      hc.aemeasurable).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact div_le_self (norm_nonneg _) (by simp)

theorem smooth_moment : Integrable (fun p => ‖(smooth S).w p‖ * |p|) S.μ := by
  have hc : Continuous fun p : ℝ => |p| := continuous_id.abs
  refine S.finite.norm.mono' ((smooth S).finite.norm.aestronglyMeasurable.mul
    hc.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
  change ‖‖S.w p / ((1 + |p| : ℝ) : ℂ)‖ * |p|‖ ≤ ‖S.w p‖
  rw [Real.norm_of_nonneg (by positivity),norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

def primitive (z : ℂ) := wave 1 z * value (smooth S) z

/-- The derivative recovers the original coefficient times a nonzero
factor. The dominated convergence argument sees only the smoothed weight. -/
theorem primitive_derivative {z : ℂ} (hz : z ∈ upper) :
    HasDerivWithinAt (primitive S) (wave 1 z * I * value S z) upper z := by
  let T := smooth S
  have h := ((dwave 1 z).hasDerivWithinAt (s := upper)).fun_mul
    (differentiable T (smooth_moment S) hz)
  have hd : Integrable (fun p => T.w p * (wave p z * (I*p))) T.μ := by
    have hc : Continuous fun p : ℝ => wave p z * (I*p) := by unfold wave; fun_prop
    refine (smooth_moment S).mono' (T.finite.aestronglyMeasurable.mul
      hc.aestronglyMeasurable) ?_
    filter_upwards [S.support] with p hp
    rw [norm_mul,norm_mul,norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (abs_nonneg _) (bound hp hz)) (norm_nonneg _)
  have he : I * value T z + (∫ p, T.w p * (wave p z * (I*p)) ∂T.μ) = I * value S z := by
    rw [value,value,← integral_const_mul,← integral_const_mul,
      ← integral_add ((integrable T hz).const_mul I) hd]
    apply integral_congr_ae
    filter_upwards [S.support] with p hp
    change I * (S.w p / ((1 + |p| : ℝ) : ℂ) * wave p z) +
      S.w p / ((1 + |p| : ℝ) : ℂ) * (wave p z * (I*p)) = _
    have hn : ((1 + |p| : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    field_simp
    rw [abs_of_nonneg hp,Complex.ofReal_add,Complex.ofReal_one]
    ring
  rw [mul_assoc,← he,mul_add,← mul_assoc]
  simp only [Complex.ofReal_one,mul_one] at h
  exact h

theorem real_primitive (t : ℝ) :
    HasDerivAt (fun r : ℝ => primitive S r) (wave 1 t * I * value S t) t := by
  have hd := primitive_derivative S (z := t) (by simp [upper])
  have h : HasDerivAt (primitive S ∘ ofReal) (wave 1 t * I * value S t * 1) t :=
    hd.comp_hasDerivAt t (by simpa using (hasDerivAt_id' t).ofReal_comp)
      (Eventually.of_forall fun y => by simp [upper])
  rwa [mul_one] at h

/-- No finite first moment, density with respect to Lebesgue measure
or upper bound on energy is required. -/
theorem unique {a b : ℝ} (hab : a < b) (h : ∀ t ∈ Ioo a b, value S t = 0)
    (r : ℝ) : value S r = 0 := by
  let f := fun t : ℝ => primitive S t
  have hd : Differentiable ℝ f := fun t => (real_primitive S t).differentiableAt
  have hz : EqOn (deriv f) 0 (Ioo a b) := by
    intro t ht
    exact (real_primitive S t).deriv.trans (by rw [h t ht,mul_zero]; rfl)
  obtain ⟨c,hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    isPreconnected_Ioo hd.differentiableOn hz
  have all : ∀ t : ℝ, f t = c := by
    intro t
    apply sub_eq_zero.mp
    exact boundary_unique (fun z => primitive S z - c)
      (fun _ hy => ((primitive_derivative S hy).sub_const c).differentiableWithinAt)
      hab (fun y hy => sub_eq_zero.mpr (hc y hy)) t
  have e : wave 1 r * I * value S r = 0 :=
    (real_primitive S r).unique ((hasDerivAt_const r c).congr_of_eventuallyEq
      (Eventually.of_forall all))
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (Complex.exp_ne_zero _) I_ne_zero)

end
end FromAxioms.SpectralUniqueness
