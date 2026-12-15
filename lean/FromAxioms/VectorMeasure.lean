import Mathlib

/-!
# Vector states as scalar measures

For any representation of the continuous functions on a compact Hausdorff
space, each vector determines a finite positive measure. A function whose
operator has dense range cannot vanish on a set of positive measure.
-/
namespace FromAxioms.VectorMeasure

open MeasureTheory Complex
open scoped InnerProductSpace ENNReal
noncomputable section

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (Φ : C(X, ℂ) →⋆ₐ[ℂ] (E →L[ℂ] E)) (x : E)

def extend (f : CompactlySupportedContinuousMap X ℝ) : C(X, ℂ) :=
  ⟨fun u => f u, continuous_ofReal.comp f.continuous⟩

def state : CompactlySupportedContinuousMap X ℝ →ₗ[ℝ] ℝ where
  toFun f := (⟪x, Φ (extend f) x⟫_ℂ).re
  map_add' f g := by
    have e : extend (f + g) = extend f + extend g := by
      ext u : 1
      exact ofReal_add (f u) (g u)
    rw [e, map_add, add_apply, inner_add_right, add_re]
  map_smul' a f := by
    have e : extend (a • f) = (a : ℂ) • extend f := by
      ext u : 1
      exact ofReal_mul a (f u)
    rw [e, map_smul, smul_apply, inner_smul_right, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rfl

def functional : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ (state Φ x) (by
    intro f hf
    let g : C(X, ℂ) := ⟨fun u => ↑(Real.sqrt (f u)), continuous_ofReal.comp
      (Real.continuous_sqrt.comp f.continuous)⟩
    have e : extend f = star g * g := by
      ext u : 1
      change (f u : ℂ) = starRingEnd ℂ ↑(Real.sqrt (f u)) * ↑(Real.sqrt (f u))
      rw [conj_ofReal, ← sq, ← ofReal_pow, Real.sq_sqrt (hf u)]
    change 0 ≤ (⟪x, Φ (extend f) x⟫_ℂ).re
    rw [e, map_mul, map_star, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    change 0 ≤ ((↑‖Φ g x‖ : ℂ) ^ 2).re
    rw [← ofReal_pow, ofReal_re]
    exact sq_nonneg _)

variable [MeasurableSpace X] [BorelSpace X]

def law : Measure X := RealRMK.rieszMeasure (functional Φ x)

instance finite : IsFiniteMeasure (law Φ x) := by unfold law; infer_instance

theorem integral_real (f : C(X, ℂ)) :
    ∫ u, (f u).re ∂law Φ x = (⟪x, Φ f x⟫_ℂ).re := by
  let r : CompactlySupportedContinuousMap X ℝ :=
    ⟨⟨fun u => (f u).re, continuous_re.comp f.continuous⟩, HasCompactSupport.of_compactSpace _⟩
  have hr : extend r + extend r = f + star f := by
    ext u : 1
    change ((f u).re : ℂ) + (f u).re = f u + starRingEnd ℂ (f u)
    apply Complex.ext <;> simp
  have e := congrArg (fun g : C(X, ℂ) => (⟪x, Φ g x⟫_ℂ).re) hr
  simp only [map_add, map_star, add_apply,
    ContinuousLinearMap.star_eq_adjoint, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right, add_re] at e
  rw [← inner_conj_symm (𝕜 := ℂ) (Φ f x) x, conj_re] at e
  change (∫ u, r u ∂(RealRMK.rieszMeasure (functional Φ x))) = _
  rw [RealRMK.integral_rieszMeasure]
  change (⟪x, Φ (extend r) x⟫_ℂ).re = _
  linarith

theorem integral (f : C(X, ℂ)) :
    ∫ u, f u ∂law Φ x = ⟪x, Φ f x⟫_ℂ := by
  have hr (g : C(X, ℂ)) : (∫ u, g u ∂law Φ x).re = (⟪x, Φ g x⟫_ℂ).re :=
    (integral_re (g.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).symm.trans (integral_real Φ x g)
  apply Complex.ext (hr f)
  have hi := hr (I • f)
  simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul, map_smul,
    smul_apply, inner_smul_right, mul_re, I_re, I_im, zero_mul, one_mul,
    zero_sub, neg_inj] at hi
  exact hi

open Filter Topology

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- A cutoff around the zero set, with uniform error after multiplication by r. -/
theorem cutoff (r : C(X, ℂ)) {δ : ℝ} (h : 0 < δ) :
    ∃ f : C(X, ℂ), ‖f‖ ≤ 1 ∧ ‖f * r‖ ≤ δ ∧
      ∀ u, ({w | r w = 0} : Set X).indicator (1 : X → ℝ) u ≤ (f u).re := by
  have hp (u) : 0 < δ + ‖r u‖ := by positivity
  let f : C(X, ℂ) := ⟨fun u => ↑(δ / (δ + ‖r u‖)),
    continuous_ofReal.comp (continuous_const.div (continuous_const.add r.continuous.norm)
      fun u => (hp u).ne')⟩
  have e (u) : ‖f u‖ = δ / (δ + ‖r u‖) :=
    (norm_real _).trans (Real.norm_of_nonneg (div_nonneg h.le (hp u).le))
  refine ⟨f, (f.norm_le zero_le_one).mpr ?_, ((f * r).norm_le h.le).mpr ?_, ?_⟩
  · intro u
    rw [e, div_le_iff₀ (hp u), one_mul]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · intro u
    rw [ContinuousMap.mul_apply, norm_mul, e, div_mul_eq_mul_div, div_le_iff₀ (hp u)]
    nlinarith [sq_nonneg δ]
  · intro u
    change _ ≤ (↑(δ / (δ + ‖r u‖)) : ℂ).re
    rw [ofReal_re, Set.indicator]
    split_ifs with hu
    · change r u = 0 at hu
      simp [hu,h.ne']
    · exact div_nonneg h.le (hp u).le

/-- Scalar spectral distributions assign no mass to a pole of the
spectral coordinate if the regularizing operator has dense range. -/
theorem ae_ne_zero (r : C(X, ℂ)) (hd : DenseRange (Φ r)) :
    ∀ᵐ u ∂law Φ x, r u ≠ 0 := by
  let Z := {u | r u = 0}
  have hz : MeasurableSet Z := (isClosed_eq r.continuous continuous_const).measurableSet
  have bound (y : E) (δ : ℝ) (hδ : 0 < δ) :
      (law Φ x).real Z ≤ ‖x‖ * (‖x - Φ r y‖ + δ * ‖y‖) := by
    obtain ⟨f,hf,hr,hi⟩ := cutoff r hδ
    have h1 : ‖Φ f (x - Φ r y)‖ ≤ ‖x - Φ r y‖ := by
      apply ((Φ f).le_opNorm _).trans
      exact mul_le_of_le_one_left (norm_nonneg _) ((NonUnitalStarAlgHom.norm_apply_le Φ f).trans hf)
    have h2 : ‖Φ f (Φ r y)‖ ≤ δ * ‖y‖ := by
      change ‖(Φ f * Φ r) y‖ ≤ _
      rw [← map_mul]
      exact ((Φ (f*r)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((NonUnitalStarAlgHom.norm_apply_le Φ _).trans hr) (norm_nonneg _))
    calc
      _ = ∫ u, Z.indicator 1 u ∂law Φ x := (integral_indicator_one hz).symm
      _ ≤ ∫ u, (f u).re ∂law Φ x := integral_mono
        ((integrable_const _).indicator hz)
        ((continuous_re.comp f.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) hi
      _ = _ := integral_real Φ x f
      _ ≤ ‖x‖ * ‖Φ f x‖ := (re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [map_sub] at h1
        simpa only [sub_add_cancel] using (norm_add_le (Φ f x - Φ f (Φ r y))
          (Φ f (Φ r y))).trans (add_le_add h1 h2)
  have h (v : E) : (law Φ x).real Z ≤ ‖x‖ * ‖x - v‖ := by
    refine (show Dense (Set.range (Φ r)) from hd).induction
      (P := fun w => (law Φ x).real Z ≤ ‖x‖ * ‖x - w‖) ?_
      (isClosed_le continuous_const (by fun_prop)) v
    rintro _ ⟨y,rfl⟩
    have ht : Tendsto (fun δ : ℝ => ‖x‖ * (‖x - Φ r y‖ + δ * ‖y‖))
        (𝓝[>] 0) (𝓝 (‖x‖ * ‖x - Φ r y‖)) := by
      have c : Continuous (fun δ : ℝ => ‖x‖ * (‖x - Φ r y‖ + δ * ‖y‖)) := by fun_prop
      simpa using (c.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun δ hδ => bound y δ hδ)
  have e : (law Φ x).real Z = 0 := le_antisymm (by simpa using h x) ENNReal.toReal_nonneg
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact ((ENNReal.toReal_eq_zero_iff _).mp e).resolve_right (measure_ne_top _ _)

end
end FromAxioms.VectorMeasure
