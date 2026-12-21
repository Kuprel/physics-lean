import math.MassMoments

/-!
# Positive readings from scalar integrals

The inner reading has one finite weight, obtained by exponential
damping. The outer average may be taken with respect to an infinite
measure, provided the constant reading is integrable.
-/
namespace Theory.MassUV
noncomputable section
set_option autoImplicit false
open Filter Set MeasureTheory

variable {μ : Measure ℝ} {A : ℝ → Reading} {w z g : ℝ → ℝ}

def sample (μ : Measure ℝ) (w z : ℝ → ℝ) : Reading :=
  fun f => ∫ u, w u * f (z u) ∂μ

theorem weighted_le (v : ∀ᵐ u ∂μ, z u ∈ Icc (0:ℝ) 1)
    (a : ∀ᵐ u ∂μ, 0 ≤ w u) {K : ℝ} (b : ∀ y ∈ Icc (0:ℝ) 1, ‖g y‖ ≤ K) :
    ∀ᵐ u ∂μ, ‖w u * g (z u)‖ ≤ w u * K := by
  filter_upwards [v,a] with u h p
  rw [norm_mul,Real.norm_of_nonneg p]
  exact mul_le_mul_of_nonneg_left (b _ h) p

theorem integrable_sample (h : Integrable w μ) (a : ∀ᵐ u ∂μ, 0 ≤ w u)
    (c : Continuous z) (v : ∀ᵐ u ∂μ, z u ∈ Icc (0:ℝ) 1) (d : Continuous g) :
    Integrable (fun u => w u * g (z u)) μ := by
  obtain ⟨K,b⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn d.continuousOn
  exact (h.mul_const K).mono' (h.aestronglyMeasurable.mul (d.comp c).aestronglyMeasurable)
    (weighted_le v a b)

theorem sample_bound (h : Integrable w μ) (a : ∀ᵐ u ∂μ, 0 ≤ w u)
    (v : ∀ᵐ u ∂μ, z u ∈ Icc (0:ℝ) 1)
    {K : ℝ} (b : ∀ y ∈ Icc (0:ℝ) 1, ‖g y‖ ≤ K) :
    ‖sample μ w z g‖ ≤ (∫ u, w u ∂μ) * K := by
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (h.mul_const K) (weighted_le v a b)

theorem positive_sample (h : Integrable w μ) (a : ∀ᵐ u ∂μ, 0 ≤ w u)
    (c : Continuous z) (v : ∀ᵐ u ∂μ, z u ∈ Icc (0:ℝ) 1) :
    Positive (sample μ w z) := by
  constructor
  · intro f g u t
    simp only [sample,mul_add,integral_add (integrable_sample h a c v u)
      (integrable_sample h a c v t)]
  · intro k f _
    simp only [sample,mul_left_comm _ k,integral_const_mul]
  intro f g u t e
  apply integral_mono_ae (integrable_sample h a c v u) (integrable_sample h a c v t)
  filter_upwards [a,v] with x p q
  exact mul_le_mul_of_nonneg_left (e _ q) p

theorem positive_average (a : ∀ᵐ x ∂μ, Positive (A x))
    (b : ∀ f, Continuous f → Integrable (fun x => A x f) μ) :
    Positive (fun g => ∫ x, A x g ∂μ) := by
  constructor
  · intro f g u v
    rw [← integral_add (b _ u) (b _ v)]
    exact integral_congr_ae (a.mono fun _ p => p.add u v)
  · intro k f u
    rw [← integral_const_mul]
    exact integral_congr_ae (a.mono fun _ p => p.mul k u)
  intro f g u v e
  exact integral_mono_ae (b _ u) (b _ v) (a.mono fun _ p => p.mono u v e)

theorem Positive.scale {B : Reading} (b : Positive B) {c : ℝ} (p : 0 ≤ c) :
    Positive (fun g => c * B g) := by
  constructor
  · intro f g u v; rw [b.add u v,mul_add]
  · intro k f u; rw [b.mul k u,mul_left_comm]
  exact fun u v e => mul_le_mul_of_nonneg_left (b.mono u v e) p

end
end Theory.MassUV
