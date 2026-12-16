import FromAxioms.DiracL2

/-!
# Strong Dirac evolution

Plancherel and dominated convergence give continuity for every L² initial
state and a strong time derivative on the full self-adjoint domain.
-/
namespace FromAxioms.DiracHamiltonian
noncomputable section
open MeasureTheory Complex Set Filter Topology
open scoped InnerProductSpace SchwartzMap FourierTransform ContDiff
open SchwartzMap FourierTransform LineDeriv
open scoped LineDeriv

theorem fourier_diff (x y : Space) : 𝓕 (x-y) = 𝓕 x - 𝓕 y :=
  map_sub (Lp.fourierTransformₗᵢ X S) x y

theorem integrated_square (x : Space) : (∫ k, ‖(𝓕 x) k‖^2) = ‖x‖^2 := by
  rw [← Lp.norm_fourier_eq x,InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (𝓕 x),
    L2.inner_def,← integral_re (L2.integrable_inner _ _)]
  exact integral_congr_ae (Eventually.of_forall fun k =>
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) ((𝓕 x) k))

/-- Passage to sequences permits one common null set for all the representatives. -/
theorem dominated {l : Filter ℝ} [l.IsCountablyGenerated] (F : ℝ → Space) (v g : Space)
    (rep : ℝ → X → S) (hr : ∀ s, ∀ᵐ k ∂volume, (𝓕 (F s - v)) k = rep s k)
    (hb : ∀ s, ∀ᵐ k ∂volume, ‖rep s k‖ ≤ 2 * ‖(𝓕 g) k‖)
    (hl : ∀ᵐ k ∂volume, Tendsto (fun s => rep s k) l (𝓝 0)) :
    Tendsto F l (𝓝 v) := by
  rw [tendsto_iff_norm_sub_tendsto_zero,tendsto_iff_seq_tendsto]
  intro u hu
  have h : Tendsto (fun n => ∫ k, ‖(𝓕 (F (u n) - v)) k‖^2)
      atTop (𝓝 (∫ _ : X, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (f := fun _ : X => 0)
      (fun k => 4 * ‖(𝓕 g) k‖^2) (fun n => (Lp.aestronglyMeasurable _).norm.pow 2)
      ((Lp.memLp (𝓕 g)).norm.integrable_sq.const_mul 4) ?_ ?_
    · intro n
      filter_upwards [hr (u n),hb (u n)] with k he hle
      rw [he,Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (rep (u n) k)]
    · filter_upwards [hl,ae_all_iff.mpr (fun n => hr (u n))] with k hk he
      simp_rw [he]
      simpa using ((hk.comp hu).norm.pow 2)
  simpa only [integrated_square,integral_zero,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,
    Function.comp_def] using h.sqrt


theorem difference_limit {l : Filter ℝ} {f : ℝ → S} {a : S} (h : Tendsto f l (𝓝 a)) :
    Tendsto (fun t => f t - a) l (𝓝 0) := by
  have hh := h.sub (tendsto_const_nhds (x := a))
  rwa [sub_self] at hh

theorem real_scalar (r : ℝ) (x : Space) : r • x = (r:ℂ) • x := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul r x,Lp.coeFn_smul (r:ℂ) x] with k h g
  rw [h,g,Pi.smul_apply,Pi.smul_apply,Complex.coe_smul]

theorem strong_continuity (m : ℝ) (x : Space) : Continuous (fun s => propagate m s x) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply dominated (fun s => propagate m s x) (propagate m t x) x
    (fun s k => mode m s k ((𝓕 x) k) - mode m t k ((𝓕 x) k))
  · intro s
    rw [fourier_diff]
    filter_upwards [prop_spec m s x,prop_spec m t x,
      Lp.coeFn_sub (𝓕 (propagate m s x)) (𝓕 (propagate m t x))] with k hs ht he
    rw [he,Pi.sub_apply,hs,ht]
  · intro s
    filter_upwards with k
    refine (norm_sub_le _ _).trans ?_
    rw [mode_norm,mode_norm,two_mul]
  · filter_upwards with k
    have h := (mode_deriv m t k ((𝓕 x) k)).continuousAt.tendsto
    exact difference_limit h

theorem slope_bound (m t s : ℝ) (k : X) (v : S) :
    ‖slope (fun r => mode m r k v) t s‖ ≤ ‖D m k v‖ := by
  by_cases h : s = t
  · simp [h]
  rw [slope_def_module,norm_smul,norm_inv]
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h)),mul_comm]
  exact mode_bound m s t k v

theorem error_bound (m t s : ℝ) (k : X) (v w : S) (hw : w = D m k v) :
    ‖slope (fun r => mode m r k v) t s - (-I) • mode m t k w‖ ≤ 2 * ‖w‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,mode_norm,norm_neg,norm_I,one_mul,hw,two_mul]
  exact add_le_add_left (slope_bound m t s k v) _

theorem diff_ae (m t s : ℝ) (x y : Space) :
    ∀ᵐ k ∂volume,
      (𝓕 (slope (fun r => propagate m r x) t s - (-I) • propagate m t y)) k =
      slope (fun r => mode m r k ((𝓕 x) k)) t s - (-I) • mode m t k ((𝓕 y) k) := by
    let z := ((s-t)⁻¹ : ℝ)
    simp only [slope_def_module,real_scalar,← Complex.coe_smul,fourier_diff,FourierTransform.fourier_smul]
    let a := 𝓕 (propagate m s x)
    let b := 𝓕 (propagate m t x)
    let c := 𝓕 (propagate m t y)
    filter_upwards [Lp.coeFn_sub ((z:ℂ) • (a - b)) ((-I) • c),
      Lp.coeFn_smul (z:ℂ) (a - b),Lp.coeFn_smul (-I) c,Lp.coeFn_sub a b,
      prop_spec m s x,prop_spec m t x,prop_spec m t y] with k he ha hb hc hs ht hy
    simp only [z,a,b,c] at he ha hb hc
    rw [he,Pi.sub_apply,ha,hb,Pi.smul_apply,Pi.smul_apply,hc,Pi.sub_apply,hs,ht,hy]

theorem strong_derivative (m t : ℝ) {x y : Space} (hxy : (x,y) ∈ (H (free m)).graph) :
    HasDerivAt (fun s => propagate m s x) ((-I) • propagate m t y) t := by
  rw [domain_action (hermitian m)] at hxy
  rw [hasDerivAt_iff_tendsto_slope]
  refine dominated _ _ y (fun s k =>
    slope (fun r => mode m r k ((𝓕 x) k)) t s - (-I) • mode m t k ((𝓕 y) k)) ?_ ?_ ?_
  · exact fun s => diff_ae m t s x y
  · intro s
    filter_upwards [hxy] with k hk
    exact error_bound m t s k _ _ hk
  · filter_upwards [hxy] with k hk
    change (𝓕 y) k = D m k ((𝓕 x) k) at hk
    rw [hk]
    have h := hasDerivAt_iff_tendsto_slope.mp (mode_deriv m t k ((𝓕 x) k))
    exact difference_limit h


end
end FromAxioms.DiracHamiltonian
