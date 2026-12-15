import FromAxioms.LorentzSpectrum

/-!
# Real spacelike smearings of a positive tempered spectrum

Let a = x + time and b = x − time in the plane of a boost. Smear the
separation inside the spacelike box 1 ≤ a,b ≤ 4. The regularity used
below is that all distributional time derivatives of the test measure
have finite variation. We use the bound on smooth functions directly.
No convergence or exchange relation for the vacuum is assumed here.
-/
namespace FromAxioms.SpacelikeSmearing
open MeasureTheory Filter Topology Complex SpectralBoost LorentzSpectrum
open scoped ContDiff
noncomputable section

def box (x : Mom) := (1 ≤ x.1 ∧ x.1 ≤ 4) ∧ (1 ≤ x.2 ∧ x.2 ≤ 4)
def smooth (σ : Measure Mom) := ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
  ∀ f : Mom → ℂ, ContDiff ℝ ∞ f → (∀ x, box x → ‖f x‖ ≤ 1) →
  ‖∫ x, iteratedDeriv d (fun y : ℝ => f (x.1+y,x.2-y)) 0 ∂σ‖ ≤ C

structure Test where
  σ : Measure Mom
  [finite : IsFiniteMeasure σ]
  nonzero : σ ≠ 0
  inside : ∀ᵐ x ∂σ, box x
  regular : smooth σ

attribute [instance] Test.finite

def wave (s t : ℝ) (p x : Mom) :=
  Complex.exp (-((t:ℂ) + I*s)*x.1*p.1 - ((t:ℂ) - I*s)*x.2*p.2)

variable (J : Test)

def transform (s t : ℝ) (p : Mom) := ∫ x, wave s t p x ∂J.σ

theorem estimate (s : ℝ) {t : ℝ} (ht : 0 ≤ t) {p x : Mom}
    (hp : 0 ≤ p.1 ∧ 0 ≤ p.2) (hx : box x) :
    ‖wave s t p x‖ ≤ damp t p ∧ damp t p ≤ 1 := by
  rw [wave,Complex.norm_exp,damp,Real.exp_le_exp,Real.exp_le_one_iff]
  simp [energy]
  constructor
  · nlinarith only [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hx.1.1)) hp.1,
      mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hx.2.1)) hp.2]
  · exact mul_nonneg ht (add_nonneg hp.1 hp.2)

private theorem diff (s t : ℝ) (p x : Mom) (d : ℕ) :
    let z := -((t:ℂ)+I*s)*p.1 + ((t:ℂ)-I*s)*p.2
    iteratedDeriv d (fun y : ℝ => wave s t p (x.1+y,x.2-y)) 0 = z^d * wave s t p x := by
  intro z
  let f := fun y : ℝ => wave s t p (x.1+y,x.2-y)
  have hf : f = fun y : ℝ => wave s t p x * Complex.exp (z*y) := by
    funext y
    simp only [f,wave,← Complex.exp_add,z,Complex.ofReal_add,Complex.ofReal_sub]
    congr 1
    ring
  have hd (y : ℝ) : HasDerivAt f (z * f y) y := by
    rw [hf]
    simpa only [Complex.ofReal_one,mul_one,mul_comm,mul_left_comm,mul_assoc] using!
      (((hasDerivAt_id' y).ofReal_comp.const_mul z).cexp.const_mul (wave s t p x))
  have h (k : ℕ) : iteratedDeriv k f = fun y => z^k * f y := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ,ih]
      funext y
      rw [((hd y).const_mul (z^k)).deriv,pow_succ,mul_assoc]
  simpa [f] using congrFun (h d) 0

theorem rapid (d : ℕ) :
    ∃ C : ℝ, ∀ s t : ℝ, |s| = 1 → 0 ≤ t → ∀ p : Mom, 0 ≤ p.1 ∧ 0 ≤ p.2 →
      ‖transform J s t p‖ ≤ C * ((1+energy p)^d)⁻¹ := by
  obtain ⟨C,hC,h⟩ := J.regular d
  obtain ⟨A,hA,ha⟩ := J.regular 0
  refine ⟨(C+A)*2^d,?_⟩
  intro s t hs ht p hp
  have sm : ContDiff ℝ ∞ (wave s t p) := by
    change ContDiff ℝ ∞ (fun x : Mom =>
      Complex.exp (-((t:ℂ)+I*s)*Complex.ofRealCLM x.1*p.1 -
        ((t:ℂ)-I*s)*Complex.ofRealCLM x.2*p.2))
    fun_prop
  have le (x : Mom) (hx : box x) := (estimate s ht hp hx).1.trans (estimate s ht hp hx).2
  have he : 0 ≤ energy p := add_nonneg hp.1 hp.2
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rcases le_total (energy p) 1 with he₁|he₁
  · have hm := ha _ sm le
    simp only [iteratedDeriv_zero,add_zero,sub_zero] at hm
    exact mul_le_mul (hm.trans (le_add_of_nonneg_left hC))
      (pow_le_pow_left₀ (by positivity) (by linarith) d) (by positivity) (by positivity)
  · have hm := h _ sm le
    simp only [diff,integral_const_mul,norm_mul,norm_pow] at hm
    let z := -((t:ℂ)+I*s)*p.1 + ((t:ℂ)-I*s)*p.2
    have hz : energy p ≤ ‖z‖ := by
      apply le_trans _ (Complex.abs_im_le_norm z)
      rw [show z.im = -s * energy p by simp [z,energy]; ring,abs_mul,abs_neg,hs,one_mul,
        abs_of_nonneg he]
    calc
      _ ≤ ‖transform J s t p‖ * (‖z‖*2)^d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d)
          (norm_nonneg _)
      _ ≤ _ := by
        rw [mul_pow,← mul_assoc,mul_comm (‖transform J s t p‖)]
        exact mul_le_mul_of_nonneg_right (hm.trans (le_add_of_nonneg_right hA)) (by positivity)

variable {n a b : ℕ} (S : Spectrum n)

theorem finite_spectrum : SigmaFinite S.μ := by
  let sets := fun m : ℕ => {p | 1/((m:ℝ)+1) ≤ damp 1 p}
  apply Measure.sigmaFinite_of_countable (Set.countable_range sets)
  · rintro _ ⟨m,rfl⟩
    exact (S.laplace 1 one_pos).measure_ge_lt_top (by positivity)
  · apply Set.eq_univ_of_forall
    intro p
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt (show 0 < damp 1 p from Real.exp_pos _)
    exact Set.mem_sUnion.mpr ⟨sets m,Set.mem_range_self m,hm.le⟩

def tempered := ∃ d : ℕ, Integrable (fun p => ((1+energy p)^d)⁻¹) S.μ

theorem tempered_projection (D : Data a b) : tempered (projected D) := by
  obtain ⟨d,hd⟩ := D.growth
  refine ⟨d,?_⟩
  change Integrable _ (Measure.map (axis a b) D.μ)
  rw [integrable_map_measure (show Measurable (fun p => ((1+energy p)^d)⁻¹) by
    unfold energy; fun_prop).aestronglyMeasurable (measurable_axis a b).aemeasurable]
  unfold axis
  split_ifs <;> simpa [Function.comp_def,energy,add_comm] using hd

def reading (s t : ℝ) := ∫ p, transform J s t p ∂S.μ

private theorem transform_limit (s : ℝ) {p : Mom} (hp : 0 ≤ p.1 ∧ 0 ≤ p.2) :
    Tendsto (fun t => transform J s t p) (𝓝[>] 0) (𝓝 (transform J s 0 p)) := by
  unfold transform
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun _ =>
      (show Continuous (wave s _ p) by unfold wave; fun_prop).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [J.inside] with x hx
    have he := estimate s (le_of_lt (show 0 < t from ht)) hp hx
    exact he.1.trans he.2
  · exact ae_of_all _ fun x => (show Continuous (fun t => wave s t p x) by
      unfold wave; fun_prop).continuousWithinAt.tendsto

theorem real_limit (h : tempered S) {s : ℝ} (hs : |s| = 1) :
    Tendsto (reading J S s) (𝓝[>] 0) (𝓝 (reading J S s 0)) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨C,hc⟩ := rapid J d
  unfold reading
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (hd.const_mul C) ?_
  · refine Eventually.of_forall fun t => ?_
    have hm : Continuous (Function.uncurry (wave s t)) := by
      unfold Function.uncurry wave
      fun_prop
    exact (hm.aestronglyMeasurable (μ := S.μ.prod J.σ)).integral_prod_right'
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [S.cone] with p hp
    exact hc s t hs (le_of_lt (show 0 < t from ht)) p hp
  · filter_upwards [S.cone] with p hp using transform_limit J s hp

theorem interchange {t : ℝ} (ht : 0 < t) (s : ℝ) :
    reading J S s t = ∫ x, ∫ p, wave s t p x ∂S.μ ∂J.σ := by
  let := finite_spectrum S
  apply integral_integral_swap
  have hm : Continuous (Function.uncurry (wave s t)) := by
    unfold Function.uncurry wave
    fun_prop
  apply ((S.laplace t ht).comp_fst J.σ).mono' hm.aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae S.cone,
    Measure.quasiMeasurePreserving_snd.ae J.inside] with u hp hx
  exact (estimate s ht.le hp hx).1

end
end FromAxioms.SpacelikeSmearing
