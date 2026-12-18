import math.BornEstimate
import math.HelmholtzSource

/-!
# Stationary scattering for a real potential in three dimensions
-/
namespace Theory.SchrodingerMath.Born
open Complex MeasureTheory Filter Metric Scattering
open scoped Real Topology InnerProductSpace BoundedContinuousFunction
noncomputable section

open SchwartzMap FourierTransform Laplacian
open scoped ContDiff

theorem plane_fourier (k : Three) (φ : Test) :
    (∫ x, plane k x * φ x) = (𝓕 φ) ((-(2*π)⁻¹ : ℝ) • k) := by
  rw [fourier_coe,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_smul_right,real_inner_comm k x,smul_eq_mul,
    show -2 * π * (-(2 * π)⁻¹ * ⟪k,x⟫_ℝ) = ⟪k,x⟫_ℝ by field_simp]
  rfl

theorem incident (k : Three) (φ : Test) :
    (∫ x, plane k x * (-(Δ φ)) x) = (↑‖k‖:ℂ)^2 * ∫ x, plane k x * φ x := by
  rw [plane_fourier,plane_fourier,QEDCoulomb.laplacian_symbol,real_smul,norm_smul,
    norm_neg,Real.norm_of_nonneg (by positivity),
    show (2*π)^2 * ((2*π)⁻¹ * ‖k‖)^2 = ‖k‖^2 by field_simp,ofReal_pow]

variable {u v : Field} {a : ℂ} {k : Three}

theorem weak (hu : HasCompactSupport (⇑u)) (a : ℂ) (k : Three) (φ : Test) :
    (∫ x, wave a k u x * (-(Δ φ)) x) + a * (4*π:ℝ) * (∫ x, u x * φ x) =
      (↑‖k‖:ℂ)^2 * ∫ x, wave a k u x * φ x := by
  have h (g : Test) :
      (∫ x, wave a k u x * g x) =
      (∫ x, plane k x * g x) - a * ∫ x, outgoing ‖k‖ u x * g x := by
    have hi : Integrable (fun x => plane k x * g x) := g.integrable.bdd_mul
      (plane k).continuous.aestronglyMeasurable (.of_forall fun x => (norm_plane k x).le)
    simp only [wave,sub_mul,mul_assoc,integral_sub hi ((tested hu ‖k‖ g).const_mul a),
      integral_const_mul]
  rw [h,h,incident]
  linear_combination -a * source hu ‖k‖ φ

/-- The stationary equation at energy c |k|², tested on Schwartz functions. -/
def Stationary (c l : ℝ) (V : Three → ℝ) (k : Three) (ψ : Three → ℂ) :=
  ∀ φ : Test, (c:ℂ) * (∫ x, ψ x * (-(Δ φ)) x) + (l:ℂ) * (∫ x, ↑(V x) * ψ x * φ x) =
    (c:ℂ) * (↑‖k‖:ℂ)^2 * ∫ x, ψ x * φ x

theorem stationary (hv : HasCompactSupport (⇑v)) (hu : Solution v a k u)
    {V : Three → ℝ} (he : ∀ x, v x = ↑(V x)) {c l : ℝ} (h : ↑c * a * (4*π:ℝ) = (l:ℂ)) :
    Stationary c l V k (wave a k u) := by
  intro φ
  have hi : (∫ x, ↑(V x) * wave a k u x * φ x) = ∫ x, u x * φ x := by
    apply integral_congr_ae
    filter_upwards with x
    rw [hu x,he x]
  rw [hi,← h]
  linear_combination (c:ℂ) * weak (hu.support hv) a k φ


theorem compact_field {f : Three → ℂ} (hc : Continuous f) (hk : HasCompactSupport f) :
    ∃ w : Field, ⇑w = f := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc
  exact ⟨.ofNormedAddCommGroup f hc C hC,rfl⟩

/-- Selection of the outgoing solution by the integral equation. -/
def Outgoing (V : Three → ℝ) (a : ℂ) (k : Three) (ψ : Three → ℂ) :=
  Continuous ψ ∧ ∀ x, ψ x = plane k x - a * ∫ y, green ‖k‖ (x-y) * (↑(V y) * ψ y)

theorem solve {V : Three → ℝ} (hv : HasCompactSupport (⇑v))
    (he : ∀ x, v x = ↑(V x)) (hu : Solution v a k u)
    (huniq : ∀ w, Solution v a k w → w = u) :
    Outgoing V a k (wave a k u) ∧
      ∀ ψ, Outgoing V a k ψ → ψ = wave a k u := by
  constructor
  · refine ⟨(plane k).continuous.sub
      (continuous_const.mul (outgoing_continuous (hu.support hv) _)),fun x => ?_⟩
    change plane k x - a * (∫ y, green ‖k‖ (x-y) * u y) = _
    congr 2
    apply integral_congr_ae
    filter_upwards with y
    rw [hu y,he y]
  · rintro ψ ⟨hc,hψ⟩
    obtain ⟨w,hw⟩ := compact_field (v.continuous.mul hc) hv.mul_right
    have h : ψ = wave a k w := by
      funext x
      rw [hψ x,wave,outgoing,hw]
      simp only [Pi.mul_apply,he]
    have h' : Solution v a k w := by
      intro x
      conv_lhs => rw [hw]
      rw [Pi.mul_apply,h]
    exact h.trans (congrArg (wave a k) (huniq w h'))



/-- At any positive scale s and mass parameter m the leading amplitude
is the Fourier integral times −l m/(2π s²). The quadratic error is
uniform on the entire energy sphere, with constants independent of k. -/
theorem scattering {V : Three → ℝ} (hV : ContDiff ℝ ∞ V) (hk : HasCompactSupport V)
    {s m : ℝ} (hs : 0 < s) (hm : 0 < m) :
    ∃ δ > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ l : ℝ, |l| < δ → ∀ k : Three, 0 < ‖k‖ →
      let a : ℂ := ↑(l*m/(2*π*s^2) : ℝ)
      ∃ ψ : Three → ℂ, Outgoing V a k ψ ∧ (∀ ψ', Outgoing V a k ψ' → ψ' = ψ) ∧
        Stationary (s^2/(2*m)) l V k ψ ∧
        ∀ k' : Three, ‖k'‖ = ‖k‖ → ∃ f : ℂ,
          Amplitude k (‖k‖⁻¹ • k') ψ f ∧
          ‖f - -a * (∫ x, exp (↑⟪k-k',x⟫_ℝ * I) * ↑(V x))‖ ≤ C * l^2 := by
  have hv : HasCompactSupport (fun x => (V x:ℂ)) := hk.comp_left ofReal_zero
  obtain ⟨w,hw⟩ := compact_field (continuous_ofReal.comp hV.continuous) hv
  have hw' : HasCompactSupport (⇑w) := hw.symm ▸ hv
  have he : ∀ x, w x = ↑(V x) := fun x => congrFun hw x
  obtain ⟨δ,hδ,C,hC,h⟩ := uniform hw' (m/(2*π*s^2))
  refine ⟨δ,hδ,C,hC,?_⟩
  intro l hl k hpos
  dsimp only
  rw [mul_div_assoc]
  obtain ⟨u,hu,huniq,hf⟩ := h l hl k hpos
  obtain ⟨ho,hi⟩ := solve hw' he hu huniq
  refine ⟨_,ho,hi,stationary hw' hu he ?_,?_⟩
  · norm_cast
    field_simp
    ring
  · intro k' hk'
    obtain ⟨h1,h2⟩ := hf k' hk'
    exact ⟨_,h1,by simpa only [linearTerm,he] using! h2⟩



end
end Theory.SchrodingerMath.Born
