import math.AdSJacobi

/-!
# The normalizability window in global AdS

The radial Klein–Gordon measure in the optical coordinate ρ is proportional
to tan(ρ)^(d−1) dρ. In x = cos² ρ this becomes one half of bulkWeight dx.
We keep the endpoints out of all integrals.
-/

namespace Theory.AdSNormal
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

def bulkWeight (d : ℝ) := powers (-d/2) (d/2-1)
def weight (b a : ℝ) := powers (b-1) (a-1)

def Normalizable (d : ℝ) (f : ℝ → ℝ) :=
  IntegrableOn (fun x => bulkWeight d x * f x ^ 2) (Ioo 0 1)

variable {a b x : ℝ}

theorem weight_pos (b a : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : 0 < weight b a x :=
  powers_pos _ _ hx

theorem weight_int (hb : 0 < b) (ha : 0 < a) :
    IntegrableOn (weight b a) (Ioo 0 1) := by
  have h := Complex.betaIntegral_convergent (u := b) (v := a)
    (by simpa using hb) (by simpa using ha)
  have hn := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h).norm
  refine IntegrableOn.congr_fun hn (fun x hx => ?_) measurableSet_Ioo
  simp only [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hx.2),
    Complex.ofReal_re, weight, powers]

theorem weighted_int (hb : 0 < b) (ha : 0 < a) {u : ℝ → ℝ} (hu : Continuous u) :
    IntegrableOn (fun x => weight b a x * u x) (Ioo 0 1) :=
  (weight_int hb ha).mul_continuousOn_of_subset hu.continuousOn measurableSet_Ioo
    isCompact_Icc Ioo_subset_Icc_self

theorem measure_identity (d l Δ : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    bulkWeight d x * envelope l Δ x ^ 2 = weight (left d Δ) (right d l) x := by
  have hx₀ := hx.1
  have hx₁ := sub_pos.mpr hx.2
  unfold bulkWeight weight envelope powers left right
  rw [mul_pow, ← Real.rpow_mul_natCast hx₀.le, ← Real.rpow_mul_natCast hx₁.le,
    mul_mul_mul_comm, ← Real.rpow_add hx₀, ← Real.rpow_add hx₁]
  push_cast
  ring_nf

theorem weighted_iff (ha : 0 < a) {u : ℝ → ℝ} (hu : Continuous u) (hu₀ : u 0 ≠ 0) :
    IntegrableOn (fun x => weight b a x * u x) (Ioo 0 1) ↔ 0 < b := by
  refine ⟨fun hi => ?_, fun hb => weighted_int hb ha hu⟩
  let g : ℝ → ℝ := fun x => (1-x)^(a-1) * u x
  have h₀ : g 0 ≠ 0 := by simp [g, hu₀]
  have hg : ∀ x : ℝ, x < 1 → ContinuousAt g x := by
    intro x hx
    have hc : ContinuousAt (fun y : ℝ => 1-y) x := by fun_prop
    exact (hc.rpow_const (.inl (sub_pos.mpr hx).ne')).mul hu.continuousAt
  have he : ∀ᶠ x in 𝓝 (0:ℝ), x < 1 ∧ g x ≠ 0 :=
    (gt_mem_nhds zero_lt_one : ∀ᶠ x in 𝓝 (0:ℝ), x < 1).and
      ((hg 0 zero_lt_one).eventually_ne h₀)
  obtain ⟨y,hy,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (he.filter_mono nhdsWithin_le_nhds)
  obtain ⟨z,hz,hzy⟩ := exists_between (show 0 < y from hy)
  have hbound : ∀ t ∈ Icc (0:ℝ) z, t < 1 ∧ g t ≠ 0 := by
    intro t ht
    rcases ht.1.eq_or_lt with h|h
    · rw [← h]
      exact ⟨zero_lt_one,h₀⟩
    exact hs ⟨h, ht.2.trans_lt hzy⟩
  have hc : ContinuousOn (fun t => (g t)⁻¹) (Icc (0:ℝ) z) := by
    intro t ht
    exact ((hg t (hbound t ht).1).inv₀ (hbound t ht).2).continuousWithinAt
  have hsub : Ioo (0:ℝ) z ⊆ Ioo 0 1 :=
    fun _ ht => ⟨ht.1,(hbound _ (Ioo_subset_Icc_self ht)).1⟩
  have hmul := (hi.mono_set hsub).mul_continuousOn_of_subset hc measurableSet_Ioo
    isCompact_Icc Ioo_subset_Icc_self
  have hpow : IntegrableOn (fun x => x^(b-1)) (Ioo (0:ℝ) z) := by
    refine hmul.congr_fun (fun t ht => ?_) measurableSet_Ioo
    have hne := (hbound t (Ioo_subset_Icc_self ht)).2
    change t^(b-1) * (1-t)^(a-1) * u t * (g t)⁻¹ = t^(b-1)
    rw [mul_assoc _ _ (u t)]
    exact mul_inv_cancel_right₀ hne _
  linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff hz).mp hpow]

theorem mode_normalizable (d l Δ : ℝ) (ha : 0 < right d l) (n : ℕ) :
    Normalizable d (mode d l Δ n) ↔ 0 < left d Δ := by
  have he : (fun x => bulkWeight d x * mode d l Δ n x ^ 2) =ᵐ[volume.restrict (Ioo (0:ℝ) 1)]
      (fun x => weight (left d Δ) (right d l) x * poly (left d Δ) (right d l) n x ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [mode, mul_pow, ← mul_assoc, measure_identity _ _ _ hx]
  unfold Normalizable IntegrableOn
  rw [integrable_congr he]
  exact weighted_iff ha ((poly_smooth _ _ _).continuous.pow 2) (by simp)

open AdSScalar in
theorem two_falloffs (d l μ : ℝ) (ha : 0 < right d l) (hBF : -(d^2)/4 ≤ μ) (n : ℕ) :
    (lower d μ * (lower d μ - d) = μ ∧ upper d μ * (upper d μ - d) = μ ∧
      lower d μ < upper d μ ∧ Normalizable d (mode d l (lower d μ) n) ∧
      Normalizable d (mode d l (upper d μ) n)) ↔ 0 < μ + d^2/4 ∧ μ + d^2/4 < 1 := by
  rw [(dimension_roots d μ _ hBF).mpr (Or.inl rfl),
    (dimension_roots d μ _ hBF).mpr (Or.inr rfl), and_iff_right rfl, and_iff_right rfl,
    mode_normalizable _ _ _ ha, mode_normalizable _ _ _ ha]
  unfold left lower upper
  have h := Real.sqrt_nonneg (d^2/4 + μ)
  have he : 0 < Real.sqrt (d^2/4 + μ) ↔ 0 < μ + d^2/4 := by
    rw [Real.sqrt_pos, add_comm]
  have hf : Real.sqrt (d^2/4 + μ) < 1 ↔ μ + d^2/4 < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow, add_comm]
  rw [← he, ← hf]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linarith,by linarith,by linarith⟩

end
end Theory.AdSNormal
