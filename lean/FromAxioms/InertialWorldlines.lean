import FromAxioms.TimelikeSteps

/-!
# Inertial frames from straight timelike worldlines

A change of charts and its inverse preserve the straight timelike
worldlines, as sets without prescribed parametrizations. A positive
clock reading selects the time orientation and reciprocal clock rates
fix the scale. Units put the light speed at one.

One nonzero spatial direction suffices. Straightness supplies the
parallelograms that causal order by itself need not preserve in 1+1
dimensions. The order bounds increments along signal rays. Continuity
is a conclusion, with finite dimensionality used to extend the linear
map continuously from the spanning rays.
-/

namespace FromAxioms.InertialWorldlines

open WorldlineOrder CausalCone TimelikeSteps
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : E × ℝ ≃ E × ℝ} {u v : E × ℝ}

section Steps
variable [Nontrivial E]

/-- A transverse timelike direction exists even with one spatial axis. -/
private theorem transverse (u : E × ℝ) :
    ∃ w : E × ℝ, ‖w.1‖ < w.2 ∧ ¬∃ c : ℝ, w = c • u := by
  by_cases he : u.1 = 0
  · obtain ⟨x, hx⟩ := exists_ne (0 : E)
    refine ⟨(x, ‖x‖ + 1), by simp, ?_⟩
    rintro ⟨c, hc⟩
    exact hx (by simpa [he] using congrArg Prod.fst hc)
  · refine ⟨(0, 1), by simp, ?_⟩
    rintro ⟨c, hc⟩
    have h : c • u.1 = 0 := congrArg Prod.fst hc.symm
    have h0 := (smul_eq_zero.mp h).resolve_right he
    simp [h0] at hc

private theorem shift_future (hf : PreservesWorldlines f) (hg : PreservesWorldlines f.symm)
    (h : CausalAuto f) (p : E × ℝ) (hu : ‖u.1‖ < u.2) (hv : ‖v.1‖ < v.2) :
    f (p + v + u) - f (p + v) = f (p + u) - f p := by
  by_cases hn : ∃ c : ℝ, v = c • u
  · obtain ⟨w, hw, hnw⟩ := transverse u
    have ha : ‖(v + w).1‖ < (v + w).2 := (norm_add_le _ _).trans_lt (add_lt_add hv hw)
    have hb : ¬∃ c : ℝ, v + w = c • u := by
      obtain ⟨c, hc⟩ := hn
      rintro ⟨d, hd⟩
      exact hnw ⟨d - c, by rw [sub_smul, ← hd, ← hc]; abel⟩
    rw [← parallelogram hf hg h (p + v) hu hw hnw, add_assoc p v w]
    exact parallelogram hf hg h p hu ha hb
  exact parallelogram hf hg h p hu hv hn

/-- A fixed timelike increment gives the same displacement everywhere.
For two arbitrary base points compare each with a common future point. -/
theorem equal_steps (hf : PreservesWorldlines f) (hg : PreservesWorldlines f.symm)
    (h : CausalAuto f) (hu : ‖u.1‖ < u.2) (p q : E × ℝ) :
    f (p + u) - f p = f (q + u) - f q := by
  obtain ⟨r, hp, hq⟩ := common_future p q
  have a := shift_future hf hg h p hu (v := r - p) hp
  have b := shift_future hf hg h q hu (v := r - q) hq
  rw [add_sub_cancel] at a b
  exact a.symm.trans b

/-- Homogeneity is derived. Express each event difference as the
difference of two timelike steps to a common future event. -/
theorem homogeneous (hf : PreservesWorldlines f) (hg : PreservesWorldlines f.symm)
    (h : CausalAuto f) (p q a : E × ℝ) : f (p + a) - f (q + a) = f p - f q := by
  obtain ⟨r, hp, hq⟩ := common_future p q
  have x := equal_steps hf hg h (u := r - p) hp (p + a) p
  have y := equal_steps hf hg h (u := r - q) hq (q + a) q
  rw [show p + a + (r - p) = r + a by abel, add_sub_cancel] at x
  rw [show q + a + (r - q) = r + a by abel, add_sub_cancel] at y
  calc
    _ = (f (r + a) - f (q + a)) - (f (r + a) - f (p + a)) := by abel
    _ = _ := by rw [x, y]; abel

end Steps

variable [Nontrivial E] [FiniteDimensional ℝ E]

/-- In every positive finite spatial dimension a bijection preserving
timelike lines both ways and one tick's orientation is affine. -/
theorem affine (hf : PreservesWorldlines f) (hg : PreservesWorldlines f.symm)
    (ht : 0 < rate f) :
    ∃ L : (E × ℝ) →L[ℝ] (E × ℝ), ∀ p, f p = f 0 + L p := by
  have h := causal_of_worldlines hf hg ht
  refine SignalFrames.affine_of_spanning_signals (homogeneous hf hg h) one_pos
    (fun d hd t hpos => ?_) CausalAffine.span_future_cone
  have hb : Before 0 (t • d) := by
    simp only [Before, sub_zero, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
      abs_of_pos hpos, smul_eq_mul]
    exact mul_lt_mul_of_pos_left hd hpos
  have hi := (h _ _).mp hb
  exact ⟨lt_of_le_of_lt (norm_nonneg _) hi, by rw [one_mul]; exact hi.le⟩

theorem continuous (hf : PreservesWorldlines f) (hg : PreservesWorldlines f.symm)
    (ht : 0 < rate f) : Continuous f := by
  obtain ⟨L, he⟩ := affine hf hg ht
  rw [show (f : E × ℝ → E × ℝ) = fun p => f 0 + L p from funext he]
  exact continuous_const.add L.continuous

/-- **Calibrated inertial changes of frame.** The clock rates measured by
the two frames agree and are positive. The scale factor is therefore one.
Spatial reflections are allowed. -/
theorem poincare (hf : PreservesWorldlines f) (hg : PreservesWorldlines f.symm)
    (ht : 0 < rate f) (hr : ClockReciprocity f) :
    ∃ L : (E × ℝ) →L[ℝ] (E × ℝ), (∀ v w, mink (L v) (L w) = mink v w) ∧
      0 < (L (0, 1)).2 ∧ ∀ p, f p = f 0 + L p := by
  have h := causal_of_worldlines hf hg ht
  obtain ⟨L, he⟩ := affine hf hg ht
  have step (x y : E × ℝ) : f y - f x = L (y - x) := by
    rw [he x, he y, map_sub]; abel
  have light (v : E × ℝ) (hv : mink v v = 0) : mink (L v) (L v) = 0 := by
    by_cases hz : v = 0
    · simp [hz, mink]
    rcases CausalAffine.lightBefore_or_neg hv hz with hp|hp
    · have a := ((lightBefore_iff_mink _ _).mp ((CausalAffine.lightBefore_map h _ _).mp hp)).1
      rwa [step, sub_zero] at a
    · have a := ((lightBefore_iff_mink _ _).mp ((CausalAffine.lightBefore_map h _ _).mp hp)).1
      rwa [step, sub_zero, map_neg, mink_neg_left, mink_neg_right, neg_neg] at a
  obtain ⟨c, hc⟩ := CausalLorentz.conformal_of_null (L : (E × ℝ) →ₗ[ℝ] (E × ℝ)) light
  have hc' (v w) : mink (L v) (L w) = c * mink v w := hc v w
  let T : E × ℝ := (0, 1)
  have hv : rate f = (L T).2 := by rw [rate, step, sub_zero]
  have hw : L (f.symm T - f.symm 0) = T := by
    rw [← step, f.apply_symm_apply, f.apply_symm_apply, sub_zero]
  have scale : rate f = c * rate f.symm := by
    have hm := hc' T (f.symm T - f.symm 0)
    rw [hw, mink_symm, CausalLorentz.mink_time_left, CausalLorentz.mink_time_left, mul_neg,
      neg_inj] at hm
    exact hv.trans hm
  have hc1 : c = 1 := by
    rw [← show rate f = rate f.symm from hr] at scale
    exact mul_right_cancel₀ ht.ne' (scale.symm.trans (one_mul _).symm)
  exact ⟨L, fun v w => by rw [hc', hc1, one_mul], ht.trans_eq hv, he⟩

omit [Nontrivial E] [FiniteDimensional ℝ E] in
/-- With no spatial direction the clock can be cubed. Both charts keep
all timelike lines and the unit tick, but doubling the input time gives
eight times the reading. -/
theorem clock_only [Subsingleton E] :
    ∃ g : E × ℝ ≃ E × ℝ, PreservesWorldlines g ∧ PreservesWorldlines g.symm ∧
      0 < rate g ∧ ClockReciprocity g ∧
      ¬∃ L : (E × ℝ) →L[ℝ] (E × ℝ), ∀ p, g p = g 0 + L p := by
  let g := (Equiv.refl E).prodCongr CausalAffine.cubeEquiv
  have any (k : E × ℝ → E × ℝ) : PreservesWorldlines k := by
    intro p v _
    refine ⟨0, (0, 1), by simp, fun t => ⟨(k (p + t • v)).2, ?_⟩⟩
    exact Prod.ext (Subsingleton.elim _ _) (by simp)
  have zero : g 0 = 0 := Prod.ext (Subsingleton.elim _ _) (by change (0 : ℝ) ^ 3 = 0; norm_num)
  have tick : g (0, 1) = (0, 1) := by simp [g, CausalAffine.cubeEquiv_apply]
  refine ⟨g, any g, any g.symm, by simp [rate, tick, zero], ?_, ?_⟩
  · have zi : g.symm 0 = 0 := g.symm_apply_eq.mpr zero.symm
    have ti : g.symm (0, 1) = (0, 1) := g.symm_apply_eq.mpr tick.symm
    simp [ClockReciprocity, rate, tick, zero, zi, ti]
  · rintro ⟨L, hl⟩
    have h1 := hl (0, 1)
    rw [zero, zero_add, tick] at h1
    have h2 := hl ((2 : ℝ) • (0, 1))
    rw [zero, zero_add, map_smul L, ← h1] at h2
    have ht := congrArg Prod.snd h2
    norm_num [g, CausalAffine.cubeEquiv_apply] at ht

end
end FromAxioms.InertialWorldlines
