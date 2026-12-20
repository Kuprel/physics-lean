import math.DriveContinuity
import math.SpatialScattering

/-!
# Continuity of the spatial source functional

Uniform convergence on the spatial support of the current suffices.
The support can change from one current to another. No smallness or
reality condition is placed on the current.
-/
namespace Theory.SpatialSource
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set Topology ScatteringResponse
variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : Source X) {A B : X → H →L[ℂ] H}

theorem smear_distance {ε : ℝ} (ha : Continuous A) (hb : Continuous B)
    (h : ∀ x ∈ region J, dist (A x) (B x) ≤ ε) (t : ℝ) :
    dist (smear J A t) (smear J B t) ≤ cost J (fun _ => 1) t * ε := by
  rw [dist_eq_norm,smear,smear,← integral_sub (smear_int J ha t) (smear_int J hb t),
    cost,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((cost_int J continuous_const t).mul_const ε)
    (ae_of_all _ fun x => ?_)
  rw [← smul_sub,norm_smul,mul_one,← dist_eq_norm]
  by_cases e : x ∈ region J
  · exact mul_le_mul_of_nonneg_left (h x e) (norm_nonneg _)
  rw [away J _ e,norm_zero,zero_mul,zero_mul]

variable {A : ℕ → X → H →L[ℂ] H}

theorem uniform_smearing (ha : ∀ n, Continuous (A n)) (hb : Continuous B)
    (h : TendstoUniformlyOn A B atTop (region J)) (r : ℝ) :
    TendstoUniformlyOn (fun n => smear J (A n)) (smear J B) atTop (Icc (-r) r) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
    (cost_cont J (continuous_const (y := 1))).continuousOn
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  have pos : 0 < |C| + 1 := by positivity
  have d := div_pos hε pos
  filter_upwards [h _ d] with n hn t ht
  refine lt_of_le_of_lt (smear_distance J hb (ha n) (fun x hx => (hn x hx).le) t) ?_
  have b : cost J (fun _ => 1) t < |C|+1 := by
    have q := (Real.le_norm_self _).trans (hC t ht)
    linarith [le_abs_self C]
  exact (mul_lt_mul_of_pos_right b d).trans_eq (mul_div_cancel₀ _ pos.ne')

theorem out_limit (F : Stone.Flow H) (x : H)
    (ha : ∀ n, Continuous (A n)) (hb : Continuous B)
    (h : TendstoUniformlyOn A B atTop (region J)) :
    Tendsto (fun n => out F (smear J (A n)) x) atTop (𝓝 (out F (smear J B) x)) := by
  obtain ⟨R,p,k⟩ := covered J
  rw [at_radius F _ (smear_regular J hb) (smear_off J B k)]
  have e := solution_limit F x (smear_regular J hb) (fun n => smear_regular J (ha n))
    (by linarith : -R ≤ R) (uniform_smearing J ha hb h R)
  exact e.congr fun n => (at_radius F _ (smear_regular J (ha n)) (smear_off J (A n) k) x).symm

theorem functional_limit (F : Stone.Flow H) (x : H)
    (ha : ∀ n, Continuous (A n)) (hb : Continuous B)
    (h : TendstoUniformlyOn A B atTop (region J)) :
    Tendsto (fun n => functional F (A n) x J) atTop (𝓝 (functional F B x J)) :=
  tendsto_const_nhds.inner (𝕜 := ℂ) (out_limit J F x ha hb h)

end
end Theory.SpatialSource
