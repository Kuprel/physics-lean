import FromAxioms.ScalarMoments

/-!
# Translation energy along a cocycle orbit

Suppose the translation Laplace amplitudes of the orbit extend as
contractions to a common strip of complex cocycle times, as in
Faulkner, arXiv:2611.11920, Lemma 21 and Proposition 4. Only a
sequence of positive Laplace parameters approaching zero is needed.

Apply Borel–Carathéodory to the rescaled differences on overlapping
disks. A uniform bound at zero propagates to each real time. Fatou
then gives the first moment there. The strip continuation itself is
a modular-theory input.
-/
namespace FromAxioms.CutEntropy
noncomputable section
open Filter Topology MeasureTheory Metric

def tube (d : ℝ) := {z : ℂ | |z.im| < d}

theorem propagate_bound {d : ℝ} (hd : 0 < d) {g : ℕ → ℂ → ℂ}
    (hol : ∀ n, DifferentiableOn ℂ (g n) (tube d))
    (cap : ∀ n z, z ∈ tube d → (g n z).re ≤ 0)
    (start : ∃ C, ∀ n, ‖g n 0‖ ≤ C) (s : ℝ) :
    ∃ C, ∀ n, ‖g n s‖ ≤ C := by
  let bounded := fun x : ℝ => ∃ C, ∀ n, ‖g n x‖ ≤ C
  have step (x r : ℝ) (hr : |r| < d) (h : bounded x) : bounded (x+r) := by
    obtain ⟨C,hC⟩ := h
    have sub : Set.MapsTo (fun z : ℂ => (x:ℂ)+z) (ball 0 d) (tube d) := by
      intro z hz
      simpa [tube] using (Complex.abs_im_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
    refine ⟨2*1*|r|/(d-|r|) + C*(d+|r|)/(d-|r|),fun n => ?_⟩
    have e := Complex.borelCaratheodory (f:=fun z => g n (x+z)) zero_lt_one
      ((hol n).comp ((differentiableOn_const (x:ℂ)).add differentiableOn_id) sub)
      (fun z hz => (cap n _ (sub hz)).trans zero_le_one) hd
      (z:=(r:ℂ)) (mem_ball_zero_iff.mpr (by simpa))
    simp only [add_zero,Complex.norm_real,Real.norm_eq_abs] at e
    rw [Complex.ofReal_add]
    exact e.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hC n) (by positivity)) (sub_nonneg.mpr hr.le)))
  obtain ⟨k,hk⟩ := exists_nat_gt (|s|/d)
  have kp : 0 < (k:ℝ) := lt_of_le_of_lt (by positivity) hk
  have h : |s/k| < d := by
    rw [abs_div,abs_of_pos kp,div_lt_iff₀ kp,mul_comm]
    exact (div_lt_iff₀ hd).mp hk
  have all (m : ℕ) : bounded (m*(s/k)) := by
    induction m with
    | zero => simpa [bounded] using start
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact step _ _ h ih
  simpa only [mul_div_cancel₀ _ kp.ne'] using all k

def laplaceSlope (t p : ℝ) := (1-Real.exp (-p*t))/t

theorem laplace_nonneg {t p : ℝ} (ht : 0 < t) (hp : 0 ≤ p) :
    0 ≤ laplaceSlope t p :=
  div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) ht.le))) ht.le

theorem laplace_le {t : ℝ} (ht : 0 < t) (p : ℝ) : laplaceSlope t p ≤ p := by
  rw [laplaceSlope,div_le_iff₀ ht]
  linarith [Real.add_one_le_exp (-p*t)]

theorem laplace_limit (p : ℝ) :
    Tendsto (fun t => laplaceSlope t p) (𝓝[>] 0) (𝓝 p) := by
  have d := ((hasDerivAt_const_mul (-p) (x:=(0:ℝ))).exp.const_sub 1).tendsto_slope_zero_right
  simpa [laplaceSlope,div_eq_inv_mul,smul_eq_mul] using! d

variable {ν : Measure ℝ} [IsFiniteMeasure ν]

theorem laplace_finite (support : ∀ᵐ p ∂ν, 0 ≤ p) {t : ℝ} (ht : 0 < t) :
    Integrable (laplaceSlope t) ν := by
  refine (integrable_const (1/t)).mono'
    (show Continuous (laplaceSlope t) by unfold laplaceSlope; fun_prop).aestronglyMeasurable ?_
  filter_upwards [support] with p hp
  rw [Real.norm_of_nonneg (laplace_nonneg ht hp)]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) ht.le

theorem moment_of_laplace (support : ∀ᵐ p ∂ν, 0 ≤ p)
    {δ : ℕ → ℝ} (pos : ∀ n, 0 < δ n) (lim : Tendsto δ atTop (𝓝[>] 0))
    {C : ℝ} (h : ∀ n, (∫ p, laplaceSlope (δ n) p ∂ν) ≤ C) :
    Integrable (fun p => p) ν := by
  refine ⟨continuous_id.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal support).mpr ?_⟩
  have b := lintegral_liminf_le (μ:=ν) (u:=atTop) (f:=fun n p => ENNReal.ofReal (laplaceSlope (δ n) p)) (fun n =>
    (show Measurable (laplaceSlope (δ n)) by unfold laplaceSlope; fun_prop).ennreal_ofReal)
  have l : (∫⁻ p : ℝ, ENNReal.ofReal p ∂ν) ≤
      liminf (fun n => ∫⁻ p, ENNReal.ofReal (laplaceSlope (δ n) p) ∂ν) atTop := by
    refine le_trans ?_ b
    exact lintegral_mono fun p => (ENNReal.tendsto_ofReal ((laplace_limit p).comp lim)).liminf_eq.ge
  by_contra hx
  have hn := le_of_not_gt hx
  obtain ⟨n,k⟩ := (eventually_lt_of_lt_liminf
    ((ENNReal.ofReal_lt_top (r:=C)).trans_le (hn.trans l))).exists
  have e := ofReal_integral_eq_lintegral_ofReal (laplace_finite support (pos n))
    (support.mono fun _ hp => laplace_nonneg (pos n) hp)
  exact k.not_ge (e.symm.le.trans (ENNReal.ofReal_le_ofReal (h n)))

/-- No assumption about the generator domain at nonzero cocycle time. -/
theorem orbit_moment {μ : ℝ → Measure ℝ} [∀ s, IsFiniteMeasure (μ s)]
    (support : ∀ s, ∀ᵐ p ∂μ s, 0 ≤ p) (base : Integrable (fun p => p) (μ 0))
    {δ : ℕ → ℝ} (pos : ∀ n, 0 < δ n) (lim : Tendsto δ atTop (𝓝[>] 0))
    {d : ℝ} (hd : 0 < d) {F : ℕ → ℂ → ℂ}
    (hol : ∀ n, DifferentiableOn ℂ (F n) (tube d))
    (cap : ∀ n z, z ∈ tube d → ‖F n z‖ ≤ 1)
    (real_axis : ∀ n (s : ℝ), (F n s - 1)/(δ n:ℂ) =
      -((∫ p, laplaceSlope (δ n) p ∂μ s : ℝ):ℂ))
    (s : ℝ) : Integrable (fun p => p) (μ s) := by
  let g := fun n z => (F n z - 1)/(δ n:ℂ)
  have b (n : ℕ) (t : ℝ) : ‖g n t‖ = ∫ p, laplaceSlope (δ n) p ∂μ t := by
    unfold g
    rw [real_axis,norm_neg,Complex.norm_real,Real.norm_of_nonneg]
    exact integral_nonneg_of_ae ((support t).mono fun _ hp => laplace_nonneg (pos n) hp)
  have start : ∃ C, ∀ n, ‖g n 0‖ ≤ C := by
    refine ⟨∫ p, p ∂μ 0,fun n => ?_⟩
    simpa only [Complex.ofReal_zero] using
      (b n 0).le.trans (integral_mono (laplace_finite (support 0) (pos n)) base
        (fun p => laplace_le (pos n) p))
  have c (n) (z) (hz : z ∈ tube d) : (g n z).re ≤ 0 := by
    unfold g
    rw [Complex.div_ofReal_re,Complex.sub_re,Complex.one_re]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((Complex.re_le_norm _).trans (cap n z hz))) (pos n).le
  obtain ⟨C,hC⟩ := propagate_bound hd (g:=g)
    (fun n => ((hol n).sub_const _).div_const _) c start s
  exact moment_of_laplace (support s) pos lim
    (C:=C) (fun n => (b n s).symm.le.trans (hC n))

end
end FromAxioms.CutEntropy
