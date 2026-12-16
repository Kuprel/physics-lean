import FromAxioms.CausalAffine

/-!
# Zeeman's theorem and the unit of time

This module finishes the proof of Zeeman's theorem (E. C. Zeeman, Causality implies the Lorentz
group, J. Math. Phys. 5, 490 (1964), doi:10.1063/1.1704140). Zeeman proved it for 3+1
dimensions; here it is proved whenever space has finite dimension at least 2: a bijection of
spacetime that keeps the order of causal locality both ways is a translation times a dilation times a
Lorentz map that keeps the direction of time. One more input, clock-rate reciprocity (motivated
by frame symmetry but not implied by its group reading), removes the dilation.

* `conformal_of_null`: a linear map that sends light-like vectors to light-like vectors
  multiplies the Minkowski product by a constant. Zeeman states this step in one sentence;
  here it is proved by testing the map on the light-like vectors `(x, ‖x‖)` and `(-x, ‖x‖)`
  and polarizing.
* `zeeman`: Zeeman's theorem, `f p = f 0 + √lam • Λ p` with `lam > 0` and `Λ` a Lorentz map
  that keeps the direction of time. The linear part comes from `affine_of_causal`.
* `future_iff_mink_neg`: two time-like vectors point the same way in time exactly when their
  Minkowski product is negative (the reverse Cauchy-Schwarz inequality).
* `poincare_of_causal`: with clock-rate reciprocity the dilation factor is 1, so every such
  change of frame is a Poincaré map `p ↦ Λ p + a`. The two clock rates are `√lam γ` and
  `γ / √lam` with `γ = (Λ (0, 1)).2`, and they agree only when `lam = 1`.
* Witnesses: `lorentz_causalAuto` (every affine bijection whose linear part is a Lorentz map
  that keeps the direction of time satisfies both hypotheses), `boost_witness` and
  `minkowski_lorentz_witness` (a boost at speed 3/5, in any space that contains a unit vector
  and in 3+1 dimensions).
* Counterexamples: `dilation_not_reciprocal` (doubling every coordinate keeps the order but
  breaks clock-rate reciprocity and is not a Poincaré map, so that hypothesis is needed) and
  `plane_not_poincare` (in one space dimension Zeeman's example satisfies both hypotheses and
  is not a Poincaré map, so the dimension hypothesis is needed).

Spatial orientation is not fixed: reflections of space satisfy every hypothesis
(`reflection_witness`, and `minkowski_reflection_witness` for `(x, t) ↦ (-x, t)` in 3+1).
-/

namespace FromAxioms.CausalLorentz

open FromAxioms.CausalCone FromAxioms.CausalAffine
open Module
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Linear maps that keep light-like vectors -/

/-- The product of the unit time vector with any vector is minus its time part. -/
theorem mink_time_left (w : E × ℝ) : mink ((0 : E), (1 : ℝ)) w = -w.2 := by
  simp [mink]

/-- The unit time vector has Minkowski square `-1`. -/
theorem mink_time_time : mink ((0 : E), (1 : ℝ)) ((0 : E), (1 : ℝ)) = -1 := by
  simp [mink]

/-- **Linear maps that keep light-like vectors are conformal.** A linear map of spacetime that
sends every light-like vector to a light-like vector multiplies the Minkowski product by a
constant `lam`. The proof tests the map on `(x, ‖x‖)` and `(-x, ‖x‖)`, which are light-like,
to find the square of each space vector and its product with the time axis, and then
polarizes. -/
theorem conformal_of_null (L : (E × ℝ) →ₗ[ℝ] (E × ℝ))
    (h : ∀ v, mink v v = 0 → mink (L v) (L v) = 0) :
    ∃ lam : ℝ, ∀ v w, mink (L v) (L w) = lam * mink v w := by
  set T : E × ℝ := ((0 : E), (1 : ℝ)) with hT
  set c := mink (L T) (L T) with hc
  have space : ∀ x : E, mink (L (x, 0)) (L (x, 0)) = -c * ‖x‖ ^ 2 ∧
      mink (L (x, 0)) (L T) = 0 := by
    intro x
    have e1 := h ((x, ‖x‖) : E × ℝ) (by rw [mink_self]; simp)
    have e2 := h ((-x, ‖x‖) : E × ℝ) (by rw [mink_self]; simp)
    rw [show ((x, ‖x‖) : E × ℝ) = ((x, 0) : E × ℝ) + ‖x‖ • T by ext <;> simp [hT]] at e1
    rw [show ((-x, ‖x‖) : E × ℝ) = -((x, 0) : E × ℝ) + ‖x‖ • T by ext <;> simp [hT]] at e2
    simp only [map_add, map_smul, map_neg, mink_add_left, mink_add_right, mink_smul_left,
      mink_smul_right, mink_neg_left, mink_neg_right, mink_symm (L T) (L (x, 0))] at e1 e2
    have hb : mink (L (x, 0)) (L T) = 0 := by
      by_cases hx : x = 0
      · subst hx
        rw [show ((0 : E), (0 : ℝ)) = 0 from rfl, map_zero]
        simp [mink]
      · have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
        have : ‖x‖ * mink (L (x, 0)) (L T) = 0 := by linear_combination (e1 - e2) / 4
        exact (mul_eq_zero.mp this).resolve_left hr
    exact ⟨by linear_combination (e1 + e2) / 2, hb⟩
  have quad : ∀ v, mink (L v) (L v) = -c * mink v v := by
    intro v
    obtain ⟨h1, h2⟩ := space v.1
    have hv : v = ((v.1, 0) : E × ℝ) + v.2 • T := by ext <;> simp [hT]
    rw [mink_self v]
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, mink_add_left, mink_add_right, mink_smul_left,
      mink_smul_right, mink_symm (L T) (L (v.1, 0))]
    linear_combination h1 + 2 * v.2 * h2
  refine ⟨-c, fun v w => ?_⟩
  have e := quad (v + w)
  simp only [map_add, mink_add_left, mink_add_right, quad v, quad w, mink_symm (L w) (L v),
    mink_symm w v] at e
  linear_combination e / 2

/-! ## Zeeman's theorem -/

section Zeeman

variable {f : E × ℝ ≃ E × ℝ}

/-- **Zeeman's theorem.** Zeeman (1964) proved this for 3+1 dimensions; here it is proved
whenever space has finite dimension at least 2. A bijection of spacetime that keeps the order
of causal locality both ways is `p ↦ f 0 + √lam • Λ p` with `lam > 0` and `Λ` a linear map that keeps the
Minkowski product and the direction of time: a translation times a dilation times an
orthochronous Lorentz map. Linearity comes from `affine_of_causal`; the linear part keeps
light-like vectors (`lightBefore_map`), so it is conformal (`conformal_of_null`), and since it
keeps the future cone the factor is positive. -/
theorem zeeman (hE : 2 ≤ finrank ℝ E) (hf : CausalAuto f) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ Λ : (E × ℝ) →L[ℝ] (E × ℝ),
      (∀ v w, mink (Λ v) (Λ w) = mink v w) ∧ 0 < (Λ (0, 1)).2 ∧
      ∀ p, f p = f 0 + Real.sqrt lam • Λ p := by
  obtain ⟨L, hL⟩ := affine_of_causal hE hf
  have step : ∀ p q, f q - f p = L (q - p) := by
    intro p q; rw [hL p, hL q, map_sub]; abel
  have null : ∀ v, mink v v = 0 → mink (L v) (L v) = 0 := by
    intro v hv
    by_cases hv0 : v = 0
    · rw [hv0, map_zero]; simp [mink]
    rcases lightBefore_or_neg hv hv0 with h | h
    · have := ((lightBefore_iff_mink _ _).mp ((lightBefore_map hf 0 v).mp h)).1
      rwa [step, sub_zero] at this
    · have := ((lightBefore_iff_mink _ _).mp ((lightBefore_map hf 0 (-v)).mp h)).1
      rwa [step, sub_zero, map_neg, mink_neg_left, mink_neg_right, neg_neg] at this
  obtain ⟨lam, hlam⟩ := conformal_of_null (L : (E × ℝ) →ₗ[ℝ] (E × ℝ)) null
  have hlam' : ∀ v w, mink (L v) (L w) = lam * mink v w := fun v w => hlam v w
  have hT : Before 0 ((0 : E), (1 : ℝ)) := by simp [Before]
  have hT' := (before_iff _ _).mp ((hf _ _).mp hT)
  rw [step, sub_zero, hlam', mink_time_time] at hT'
  have hlam0 : 0 < lam := by linarith [hT'.1]
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hss : (Real.sqrt lam)⁻¹ * (Real.sqrt lam)⁻¹ * lam = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hlam0.le, inv_mul_cancel₀ hlam0.ne']
  refine ⟨lam, hlam0, (Real.sqrt lam)⁻¹ • L, fun v w => ?_, ?_, fun p => ?_⟩
  · simp only [smul_apply, mink_smul_left, mink_smul_right, hlam']
    linear_combination (mink v w) * hss
  · simp only [smul_apply, Prod.smul_snd, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hs) hT'.2
  · rw [smul_apply, smul_inv_smul₀ hs.ne', hL p]

/-- **Reverse Cauchy-Schwarz.** Two time-like vectors point the same way in time exactly when
their Minkowski product is negative. -/
theorem future_iff_mink_neg {v w : E × ℝ} (hv : mink v v < 0) (hw : mink w w < 0) :
    (0 < v.2 ↔ 0 < w.2) ↔ mink v w < 0 := by
  rw [mink_self] at hv hw
  have hv' : ‖v.1‖ < |v.2| := by
    have := sq_lt_sq.mp (by linarith : ‖v.1‖ ^ 2 < v.2 ^ 2); rwa [abs_norm] at this
  have hw' : ‖w.1‖ < |w.2| := by
    have := sq_lt_sq.mp (by linarith : ‖w.1‖ ^ 2 < w.2 ^ 2); rwa [abs_norm] at this
  have hp : ‖v.1‖ * ‖w.1‖ < |v.2 * w.2| := by
    rw [abs_mul]; exact mul_lt_mul'' hv' hw' (norm_nonneg _) (norm_nonneg _)
  have hi := abs_le.mp (abs_real_inner_le_norm v.1 w.1)
  have hv0 : v.2 ≠ 0 := by
    intro h; rw [h, abs_zero] at hv'; linarith [norm_nonneg v.1]
  have hw0 : w.2 ≠ 0 := by
    intro h; rw [h, abs_zero] at hw'; linarith [norm_nonneg w.1]
  rw [mink]
  rcases hv0.lt_or_gt with a | a <;> rcases hw0.lt_or_gt with b | b
  · rw [abs_of_pos (mul_pos_of_neg_of_neg a b)] at hp
    exact iff_of_true ⟨fun h => (lt_asymm h a).elim, fun h => (lt_asymm h b).elim⟩
      (by linarith [hi.2])
  · rw [abs_of_neg (mul_neg_of_neg_of_pos a b)] at hp
    exact iff_of_false (fun h => (lt_asymm (h.mpr b) a).elim)
      (not_lt.mpr (by linarith [hi.1]))
  · rw [abs_of_neg (mul_neg_of_pos_of_neg a b)] at hp
    exact iff_of_false (fun h => (lt_asymm (h.mp a) b).elim)
      (not_lt.mpr (by linarith [hi.1]))
  · rw [abs_of_pos (mul_pos a b)] at hp
    exact iff_of_true ⟨fun _ => b, fun _ => a⟩ (by linarith [hi.2])

/-- **Clock-rate reciprocity fixes the unit: every change of frame is a Poincaré map.** When
space has at least two (finitely many) dimensions, a bijection of spacetime that keeps the
order of causal locality both ways and satisfies clock-rate reciprocity is `p ↦ f 0 + Λ p` with `Λ` a
linear map that keeps the Minkowski product and the direction of time. By `zeeman`,
`f p = f 0 + √lam • Λ p`; then the new frame finds the old clock ticking at `√lam γ` and the
old frame finds the new clock ticking at `γ / √lam`, with `γ = (Λ (0, 1)).2 > 0`, so
reciprocity gives `lam = 1`. -/
theorem poincare_of_causal (hE : 2 ≤ finrank ℝ E) (hf : CausalAuto f)
    (hr : ClockReciprocity f) :
    ∃ Λ : (E × ℝ) →L[ℝ] (E × ℝ), (∀ v w, mink (Λ v) (Λ w) = mink v w) ∧
      0 < (Λ (0, 1)).2 ∧ ∀ p, f p = f 0 + Λ p := by
  obtain ⟨lam, hlam, Λ, hΛ, ht, hfΛ⟩ := zeeman hE hf
  set s := Real.sqrt lam with hs_def
  have hs : 0 < s := Real.sqrt_pos.mpr hlam
  set T : E × ℝ := ((0 : E), (1 : ℝ)) with hT
  have step : ∀ p q, f q - f p = s • Λ (q - p) := by
    intro p q; rw [hfΛ p, hfΛ q, map_sub, smul_sub]; abel
  have r1 : rate f = s * (Λ T).2 := by
    rw [rate, step, sub_zero, Prod.smul_snd, smul_eq_mul]
  set u := f.symm T - f.symm 0 with hu_def
  have hu : s • Λ u = T := by rw [← step, f.apply_symm_apply, f.apply_symm_apply, sub_zero]
  have r2 : rate f.symm = (Λ T).2 / s := by
    have e := hΛ u T
    rw [show Λ u = s⁻¹ • T by rw [← hu, inv_smul_smul₀ hs.ne'], mink_smul_left, mink_time_left,
      mink_symm, mink_time_left] at e
    show u.2 = _
    rw [div_eq_inv_mul]
    linarith
  have hs1 : s = 1 := by
    have h : s * (Λ T).2 = (Λ T).2 / s := by rw [← r1, ← r2]; exact hr
    rw [eq_div_iff hs.ne'] at h
    have h2 : (s * s - 1) * (Λ T).2 = 0 := by linear_combination h
    have h3 : s * s = 1 := by
      have := (mul_eq_zero.mp h2).resolve_right ht.ne'; linarith
    exact (mul_self_eq_one_iff.mp h3).resolve_right (by linarith)
  exact ⟨Λ, hΛ, ht, fun p => by rw [hfΛ p, hs1, one_smul]⟩

end Zeeman

/-! ## Witnesses -/

/-- **Witness: Poincaré maps satisfy both hypotheses.** Every bijection `p ↦ Λ p + a` whose
linear part `Λ` keeps the Minkowski product and the direction of time keeps the order of causal locality
both ways and satisfies clock-rate reciprocity. When space is finite-dimensional, where every
such `Λ` is invertible, `poincare_of_causal` therefore describes exactly the changes of frame
that meet its hypotheses. -/
theorem lorentz_causalAuto (Λ : (E × ℝ) →ₗ[ℝ] (E × ℝ))
    (hΛ : ∀ v w, mink (Λ v) (Λ w) = mink v w) (ht : 0 < (Λ (0, 1)).2) (a : E × ℝ)
    (f : E × ℝ ≃ E × ℝ) (hf : ∀ p, f p = Λ p + a) :
    CausalAuto f ∧ ClockReciprocity f := by
  set T : E × ℝ := ((0 : E), (1 : ℝ)) with hT
  have step : ∀ p q, f q - f p = Λ (q - p) := by
    intro p q; rw [hf, hf, map_sub]; abel
  have hT2 : (0 : ℝ) < T.2 := by simp [hT]
  refine ⟨fun p q => ?_, ?_⟩
  · rw [before_iff, before_iff, step, hΛ]
    by_cases hd : mink (q - p) (q - p) < 0
    · have h1 := future_iff_mink_neg (v := T) (by rw [hT, mink_time_time]; norm_num) hd
      have h2 := future_iff_mink_neg (v := Λ T) (by rw [hΛ, hT, mink_time_time]; norm_num)
        (by rw [hΛ]; exact hd)
      rw [hΛ] at h2
      simp only [hT2, ht, true_iff] at h1 h2
      exact and_congr Iff.rfl (h1.trans h2.symm)
    · exact iff_of_false (fun h => hd h.1) (fun h => hd h.1)
  · show (f T - f 0).2 = (f.symm T - f.symm 0).2
    rw [step, sub_zero]
    have hu : Λ (f.symm T - f.symm 0) = T := by
      rw [← step, f.apply_symm_apply, f.apply_symm_apply, sub_zero]
    have e := hΛ (f.symm T - f.symm 0) T
    rw [hu, hT, mink_time_left, mink_symm, mink_time_left] at e
    linarith

/-- The boost along a unit vector `e` at speed 3/5, with time dilation factor `γ = 5/4`:
`(x, t) ↦ (x + (⟪e, x⟫ / 4 + 3 t / 4) e, 5 t / 4 + 3 ⟪e, x⟫ / 4)`. -/
noncomputable def boost (e : E) : (E × ℝ) →ₗ[ℝ] (E × ℝ) where
  toFun p := (p.1 + ((1 / 4) * ⟪e, p.1⟫_ℝ + (3 / 4) * p.2) • e,
    (5 / 4) * p.2 + (3 / 4) * ⟪e, p.1⟫_ℝ)
  map_add' p q := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; module
    · simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring
  map_smul' c p := by
    ext
    · simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul,
        RingHom.id_apply]
      module
    · simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul,
        RingHom.id_apply]
      ring

/-- The boost applied to a vector. -/
theorem boost_apply (e : E) (p : E × ℝ) :
    boost e p = (p.1 + ((1 / 4) * ⟪e, p.1⟫_ℝ + (3 / 4) * p.2) • e,
      (5 / 4) * p.2 + (3 / 4) * ⟪e, p.1⟫_ℝ) := rfl

/-- The boost along `-e` undoes the boost along `e`. -/
theorem boost_neg_boost {e : E} (he : ‖e‖ = 1) (p : E × ℝ) : boost (-e) (boost e p) = p := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  ext
  · simp only [boost_apply, inner_add_right, inner_smul_right, inner_neg_left, hee]
    module
  · simp only [boost_apply, inner_add_right, inner_smul_right, inner_neg_left, hee]
    ring

/-- The boost keeps the Minkowski product. -/
theorem mink_boost {e : E} (he : ‖e‖ = 1) (v w : E × ℝ) :
    mink (boost e v) (boost e w) = mink v w := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  simp only [mink, boost_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, hee, real_inner_comm e, conj_trivial]
  ring

/-- **Witness: a boost.** For a unit vector `e`, the boost at speed 3/5 along `e` keeps the
order of causal locality both ways and satisfies clock-rate reciprocity, and it sends the clock at rest at
the origin, one tick later, to `((3/4) e, 5/4)`: the new frame sees it move at speed 3/5 and
tick slower by the factor 5/4. -/
theorem boost_witness {e : E} (he : ‖e‖ = 1) :
    ∃ f : E × ℝ ≃ E × ℝ, CausalAuto f ∧ ClockReciprocity f ∧
      f ((0 : E), (1 : ℝ)) = ((3 / 4 : ℝ) • e, 5 / 4) := by
  have he' : ‖-e‖ = 1 := by rw [norm_neg, he]
  let f : E × ℝ ≃ E × ℝ :=
    { toFun := boost e
      invFun := boost (-e)
      left_inv := boost_neg_boost he
      right_inv := fun p => by
        have := boost_neg_boost he' p
        rwa [neg_neg] at this }
  have ht : 0 < (boost e ((0 : E), (1 : ℝ))).2 := by
    rw [boost_apply]; simp only [inner_zero_right]; norm_num
  obtain ⟨h1, h2⟩ := lorentz_causalAuto (boost e) (mink_boost he) ht 0 f
    (fun p => (add_zero _).symm)
  refine ⟨f, h1, h2, ?_⟩
  show boost e ((0 : E), (1 : ℝ)) = _
  rw [boost_apply]
  ext <;> simp only [inner_zero_right] <;> norm_num

/-- **Witness in 3+1 Minkowski space.** For three-dimensional Euclidean space the dimension
hypothesis holds, and a boost at speed 3/5 along the first axis meets the hypotheses of
`poincare_of_causal` while moving the clock at rest at the origin. -/
theorem minkowski_lorentz_witness :
    2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
    ∃ f : EuclideanSpace ℝ (Fin 3) × ℝ ≃ EuclideanSpace ℝ (Fin 3) × ℝ,
      CausalAuto f ∧ ClockReciprocity f ∧
      f (0, 1) = ((3 / 4 : ℝ) • EuclideanSpace.single 0 1, 5 / 4) := by
  refine ⟨by simp, boost_witness ?_⟩
  simp

/-- **Witness: reflections and rotations of space.** For any linear isometry `R` of space, the
map `(x, t) ↦ (R x, t)` keeps the order of causal locality both ways and satisfies clock-rate reciprocity.
With `R` a reflection this shows that the hypotheses do not fix the orientation of space. -/
theorem reflection_witness (R : E ≃ₗᵢ[ℝ] E) :
    ∃ f : E × ℝ ≃ E × ℝ, CausalAuto f ∧ ClockReciprocity f ∧ ∀ p, f p = (R p.1, p.2) := by
  let Λ : (E × ℝ) →ₗ[ℝ] (E × ℝ) := (R.toLinearEquiv : E →ₗ[ℝ] E).prodMap LinearMap.id
  have hΛ : ∀ p, Λ p = (R p.1, p.2) := fun p => rfl
  let f : E × ℝ ≃ E × ℝ := R.toLinearEquiv.toEquiv.prodCongr (Equiv.refl ℝ)
  have hf : ∀ p, f p = Λ p + 0 := fun p => by rw [add_zero]; rfl
  obtain ⟨h1, h2⟩ := lorentz_causalAuto Λ (fun v w => by simp [mink, hΛ]) (by simp [hΛ]) 0 f hf
  exact ⟨f, h1, h2, fun p => rfl⟩

/-- **Witness in 3+1: a reflection.** In three-dimensional Euclidean space the point reflection
`(x, t) ↦ (-x, t)`, which reverses the orientation of space, keeps the order of causal locality both ways
and satisfies clock-rate reciprocity. -/
theorem minkowski_reflection_witness :
    ∃ f : EuclideanSpace ℝ (Fin 3) × ℝ ≃ EuclideanSpace ℝ (Fin 3) × ℝ,
      CausalAuto f ∧ ClockReciprocity f ∧ ∀ p, f p = (-p.1, p.2) := by
  obtain ⟨f, h1, h2, h3⟩ := reflection_witness (LinearIsometryEquiv.neg ℝ :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
  exact ⟨f, h1, h2, fun p => by rw [h3]; rfl⟩

/-! ## Counterexamples -/

/-- **Counterexample: the unit condition is needed.** Doubling every coordinate keeps the
order of causal locality both ways, but the new frame finds a resting clock ticking at rate 2 while the old
frame finds the new resting clock ticking at rate 1/2. It is not a Poincaré map: no linear
map that keeps the Minkowski product gives it, since it doubles the time vector. This holds
for every space, including those of dimension at least 2, so clock-rate reciprocity cannot be
dropped from `poincare_of_causal`. -/
theorem dilation_not_reciprocal :
    ∃ f : E × ℝ ≃ E × ℝ, (∀ p, f p = (2 : ℝ) • p) ∧ CausalAuto f ∧ rate f = 2 ∧
      rate f.symm = 1 / 2 ∧ ¬ ClockReciprocity f ∧
      ¬ ∃ Λ : (E × ℝ) →L[ℝ] (E × ℝ), (∀ v w, mink (Λ v) (Λ w) = mink v w) ∧
        ∀ p, f p = f 0 + Λ p := by
  obtain ⟨f, hf, he⟩ := causalAuto_witness (LinearIsometryEquiv.refl ℝ E) two_pos 0
  have he' : ∀ p, f p = (2 : ℝ) • p := fun p => by rw [he, add_zero]; rfl
  have r1 : rate f = 2 := by simp [rate, he']
  have h0 : f.symm 0 = 0 := by rw [Equiv.symm_apply_eq, he', smul_zero]
  have h1 : f.symm ((0 : E), (1 : ℝ)) = ((0 : E), (1 / 2 : ℝ)) := by
    rw [Equiv.symm_apply_eq, he']; ext <;> simp
  have r2 : rate f.symm = 1 / 2 := by
    simp only [rate, h0, h1, sub_zero]
  refine ⟨f, he', hf, r1, r2, fun h => ?_, ?_⟩
  · rw [ClockReciprocity, r1, r2] at h
    norm_num at h
  · rintro ⟨Λ, hΛ, hfΛ⟩
    have hT : Λ ((0 : E), (1 : ℝ)) = (2 : ℝ) • ((0 : E), (1 : ℝ)) := by
      have := hfΛ ((0 : E), (1 : ℝ))
      rw [he', he', smul_zero, zero_add] at this
      exact this.symm
    have e := hΛ ((0 : E), (1 : ℝ)) ((0 : E), (1 : ℝ))
    rw [hT, mink_smul_left, mink_smul_right, mink_time_time] at e
    norm_num at e

/-- **Counterexample: the dimension condition is needed.** In one space dimension, Zeeman's
map of `plane_example` keeps the order both ways and satisfies clock-rate reciprocity, but it
is not of the form `p ↦ f 0 + Λ p` for any linear `Λ`, let alone a Lorentz map. -/
theorem plane_not_poincare :
    CausalAuto planeMap ∧ ClockReciprocity planeMap ∧
    ¬ ∃ Λ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), (∀ v w, mink (Λ v) (Λ w) = mink v w) ∧
      0 < (Λ (0, 1)).2 ∧ ∀ p, planeMap p = planeMap 0 + Λ p := by
  obtain ⟨_, h1, h2, h3⟩ := plane_example
  exact ⟨h1, h2, fun ⟨Λ, _, _, hΛ⟩ => h3 ⟨Λ, hΛ⟩⟩

end FromAxioms.CausalLorentz
