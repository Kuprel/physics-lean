import FromAxioms.SpinStatistics

/-!
# Complex boost covariance from real spectral data

The two light-cone momenta are (E−p)/2 and (E+p)/2. A positive two-point
spectral measure pushes forward to their quadrant. No mass shell,
particle expansion, complex covariance or boundary analyticity is assumed.
A real boost rescales the two momenta inversely. Its weight n for the
diagonal two-point function counts the spinor indices of one field.
-/
namespace FromAxioms.SpectralBoost
open MeasureTheory Filter Topology Complex
noncomputable section

abbrev Mom := ℝ × ℝ
def energy (p : Mom) := p.1 + p.2
def boost (x : ℝ) (p : Mom) : Mom := (x*p.1,x⁻¹*p.2)
def damp (r : ℝ) (p : Mom) := Real.exp (-r*energy p)

structure Spectrum (n : ℕ) where
  μ : Measure Mom
  cone : ∀ᵐ p ∂μ, 0 ≤ p.1 ∧ 0 ≤ p.2
  laplace : ∀ r : ℝ, 0 < r → Integrable (damp r) μ
  cov : ∀ x : ℝ, 0 < x → Measure.map (boost x) μ = ENNReal.ofReal (x^n) • μ

variable {n : ℕ} (S : Spectrum n)

def kernel (r : ℝ) (z : ℂ) (p : Mom) :=
  Complex.exp (-(r:ℂ) * (z * p.1 + z⁻¹ * p.2))

def slope (r : ℝ) (z : ℂ) (p : Mom) :=
  kernel r z p * (-(r:ℂ) * (p.1 - (p.2:ℂ) / z^2))

def value (r : ℝ) (z : ℂ) := ∫ p, kernel r z p ∂S.μ
def mass (r : ℝ) := ∫ p, damp r p ∂S.μ

private theorem analytic_kernel (r : ℝ) (z : ℂ) (hz : z ≠ 0) (p : Mom) :
    HasDerivAt (fun w => kernel r w p) (slope r z p) z := by
  have h := ((((hasDerivAt_id' z).mul_const (p.1:ℂ)).add
    (((hasDerivAt_id' z).inv hz).mul_const (p.2:ℂ))).const_mul (-(r:ℂ))).cexp
  convert! h using 1
  simp only [slope,kernel,Pi.add_apply,Pi.inv_apply]
  ring

theorem moment {c : ℝ} (hc : 0 < c) :
    Integrable (fun p => energy p * damp c p) S.μ := by
  have hh := half_pos hc
  apply ((S.laplace (c/2) hh).const_mul (c/2)⁻¹).mono'
  · exact (show Continuous (fun p => energy p * damp c p) by unfold damp energy; fun_prop).aestronglyMeasurable
  filter_upwards [S.cone] with p hp
  have he : 0 ≤ energy p := add_nonneg hp.1 hp.2
  unfold damp
  rw [Real.norm_of_nonneg (mul_nonneg he (Real.exp_pos _).le),
    le_inv_mul_iff₀ hh,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp ((c/2)*energy p))) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,show c / 2 * energy p + -c * energy p = -(c/2)*energy p by ring]

private theorem control {r a : ℝ} (hr : 0 < r) {z : ℂ} (h : a < z.re) (hi : a < z⁻¹.re)
    {p : Mom} (hp : 0 ≤ p.1 ∧ 0 ≤ p.2) : ‖kernel r z p‖ ≤ damp (r*a) p := by
  rw [kernel,Complex.norm_exp,damp,Real.exp_le_exp]
  simp only [neg_mul,neg_re,add_re,mul_re,ofReal_re,ofReal_im,mul_zero,zero_mul,sub_zero]
  unfold energy
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.le hp.1) hr.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi.le hp.2) hr.le]

private theorem derivative_bound {r a b : ℝ} (hr : 0 < r) {z : ℂ} (h : a < z.re)
    (hi : a < z⁻¹.re) (hb : ‖z⁻¹‖^2 < b) {p : Mom} (hp : 0 ≤ p.1 ∧ 0 ≤ p.2) :
    ‖slope r z p‖ ≤ r*(1+b) * (energy p * damp (r*a) p) := by
  have heu : 0 ≤ p.1 := hp.1
  have hev : 0 ≤ p.2 := hp.2
  have hb' := (sq_nonneg _).trans hb.le
  have he : ‖(p.1:ℂ) - (p.2:ℂ) / z^2‖ ≤ (1+b) * energy p := by
    apply (norm_sub_le ..).trans
    rw [div_eq_mul_inv,← inv_pow,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg heu,Real.norm_of_nonneg hev,energy]
    nlinarith [mul_le_mul_of_nonneg_left hb.le hev]
  rw [slope,norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg hr.le]
  refine (mul_le_mul (control hr h hi hp) (mul_le_mul_of_nonneg_left he hr.le)
    (by positivity) (Real.exp_pos _).le).trans ?_
  exact le_of_eq (by ring)

def domain := {z : ℂ | 0 < z.re}

theorem analytic {r : ℝ} (hr : 0 < r) : AnalyticOnNhd ℂ (value S r) domain := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const Complex.continuous_re)
  intro z hz
  change 0 < z.re at hz
  have hn : z ≠ 0 := fun he => by simp [he] at hz
  have hi : 0 < z⁻¹.re := by rw [inv_re]; exact div_pos hz (normSq_pos.mpr hn)
  let a := min z.re z⁻¹.re / 2
  have ha : 0 < a := half_pos (lt_min hz hi)
  have h1 : a < z.re := (half_lt_self (lt_min hz hi)).trans_le (min_le_left ..)
  have h2 : a < z⁻¹.re := (half_lt_self (lt_min hz hi)).trans_le (min_le_right ..)
  let b := ‖z⁻¹‖^2 + 1
  let U := {w : ℂ | a < w.re ∧ a < w⁻¹.re ∧ ‖w⁻¹‖^2 < b}
  have hu : U ∈ 𝓝 z := by
    have hc := continuousAt_id.inv₀ hn
    exact (Complex.continuous_re.continuousAt.eventually (lt_mem_nhds h1)).and
      (((Complex.continuous_re.continuousAt.comp hc).eventually (lt_mem_nhds h2)).and
        ((hc.norm.pow 2).eventually (gt_mem_nhds (show ‖z⁻¹‖^2 < b by unfold b; linarith))))
  have hmeas (w : ℂ) : AEStronglyMeasurable (kernel r w) S.μ :=
    (show Continuous (kernel r w) by unfold kernel; fun_prop).aestronglyMeasurable
  have hint : Integrable (kernel r z) S.μ := by
    apply (S.laplace (r*a) (mul_pos hr ha)).mono' (hmeas _)
    filter_upwards [S.cone] with p hp using control hr h1 h2 hp
  have hmeas' : AEStronglyMeasurable (slope r z) S.μ :=
    (show Continuous (slope r z) by unfold slope kernel; fun_prop).aestronglyMeasurable
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kernel r) (F' := slope r) hu (Eventually.of_forall hmeas)
    hint hmeas' (by
      filter_upwards [S.cone] with p hp
      exact fun w hw => derivative_bound hr hw.1 hw.2.1 hw.2.2 hp)
    ((moment S (mul_pos hr ha)).const_mul (r*(1+b))) (by
      refine ae_of_all _ fun p w hw => analytic_kernel r w ?_ p
      have hh := ha.trans hw.1
      exact fun he => by simp [he] at hh)
  exact hd.2.differentiableAt.differentiableWithinAt

theorem real_boost (r : ℝ) {x : ℝ} (hx : 0 < x) :
    value S r x = (x:ℂ)^n * mass S r := by
  have hb : Measurable (boost x) := (show Continuous (boost x) by unfold boost; fun_prop).measurable
  have hd : Continuous (damp r) := by unfold damp energy; fun_prop
  have he : kernel r x = fun p => Complex.ofReal (damp r (boost x p)) := by
    ext p
    all_goals simp [kernel,damp,boost,energy]
  rw [value,he,integral_complex_ofReal,← integral_map hb.aemeasurable hd.aestronglyMeasurable,
    S.cov x hx,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,mass]
  push_cast
  rfl

theorem complex_boost {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : 0 < z.re) :
    value S r z = z^n * mass S r := by
  have ha : AnalyticOnNhd ℂ (fun w : ℂ => w^n * mass S r) domain := fun _ _ => by fun_prop
  have hc : IsPreconnected domain := (convex_halfSpace_gt reLm.isLinear 0).isPreconnected
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact fun he => (show 1 < x from hx).ne' (Complex.ofReal_eq_one.mp he)
  have eq : ∀ᶠ t : ℝ in 𝓝[>] 1, value S r t = (t:ℂ)^n * mass S r := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact real_boost S r (zero_lt_one.trans ht)
  exact (analytic S hr).eqOn_of_preconnected_of_frequently_eq ha hc
    (show (1:ℂ) ∈ domain by simp [domain]) (ht.frequently eq.frequently) hz

end
end FromAxioms.SpectralBoost
