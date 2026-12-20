import math.DropletResponse

/-!
# A compact spacetime test with prescribed classical phase

Weight a normalized bump by the reciprocal of the classical occupation.
The disk field is smooth and strictly positive everywhere in this chart.
The test has no dependence on the rank.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Filter Topology SpatialSource
open scoped ContDiff

theorem classical_pos (p : Place) : 0 < upper black p := by
  have h := chart p.1 (exp_pos p.2)
  rw [upper, h.potential]
  exact div_pos h.posA (add_pos h.posA h.posB)

theorem classical_ne (p : Place) : classical p ≠ 0 := Complex.ofReal_ne_zero.mpr (classical_pos p).ne'

theorem upper_smooth : ContDiff ℝ ∞ (upper black) := by
  have hd : ContDiff ℝ ∞ (fun p : Place => delta p.1 (exp p.2)) :=
    ((contDiff_fst.norm_sq ℂ).add (contDiff_snd.exp.pow 2)).sub contDiff_const
  have hg : ContDiff ℝ ∞ (fun p : Place => gap p.1 (exp p.2)) :=
    ((hd.pow 2).add (contDiff_const.mul (contDiff_snd.exp.pow 2))).sqrt
      (by intro p; dsimp; positivity)
  rw [show upper black = fun p => 1/2 - delta p.1 (exp p.2) / (2 * gap p.1 (exp p.2)) from
    funext fun p => disk_exact p.1 (exp_pos _)]
  exact contDiff_const.sub (hd.div (contDiff_const.mul hg) (by intro p; dsimp [gap]; positivity))

def sample : ContDiffBump (0 : ℝ × Place) := ⟨1,2,by norm_num,by norm_num⟩

def calibrated (c : ℂ) : Current where
  val q := Complex.ofReal (sample.normed volume q / upper black q.2) * c
  property := by
    constructor
    · have u : ContDiff ℝ ∞ (fun q : ℝ × Place => sample.normed volume q / upper black q.2) :=
        sample.contDiff_normed.div (upper_smooth.comp contDiff_snd) (fun x => (classical_pos x.2).ne')
      exact (Complex.ofRealCLM.contDiff.comp u).mul contDiff_const
    · refine HasCompactSupport.intro (sample.hasCompactSupport_normed (μ := volume)).isCompact ?_
      intro q h
      simp [image_eq_zero_of_notMem_tsupport h]

theorem calibration (c : ℂ) : classicalResponse (calibrated c) = Complex.exp (-Complex.I * c) := by
  have h (t : ℝ) (p : Place) :
      (calibrated c).val (t,p) • classical p = sample.normed volume (t,p) • c := by
    change Complex.ofReal (sample.normed volume (t,p) / upper black p) * c * Complex.ofReal (upper black p) = _
    rw [mul_right_comm, ← Complex.ofReal_mul, div_mul_cancel₀ _ (classical_pos p).ne', Complex.real_smul]
  simp only [classicalResponse, SpatialSource.phase, smear, h]
  rw [← integral_prod (fun q : ℝ × Place => sample.normed volume q • c)
    (sample.integrable_normed.smul_const c)]
  exact congrArg (fun z => Complex.exp (-Complex.I*z)) (sample.integral_normed_smul volume c)

theorem sign_test :
    Tendsto (fun m => matrixResponse (m+1) (calibrated (-π))) atTop (𝓝 (-1)) := by
  have h := (generating_limit (calibrated (-π))).1
  rwa [calibration, neg_mul_neg, mul_comm Complex.I, Complex.exp_pi_mul_I] at h

theorem visible :
    ∀ᶠ m in atTop, matrixResponse (m+1) (calibrated (-π)) ≠ 1 :=
  sign_test.eventually (eventually_ne_nhds (by norm_num))

end
end Theory.Droplet
