import math.ChargeSamples
import Mathlib.Algebra.Order.Chebyshev

/-!
# Squared Fourier samples and collision counts

The total squared amplitude on the grid is the grid size times the
number of ordered pairs of states with the same joint charge. This
identity is phase independent whenever the phases are constant within
each charge sector and have modulus one.
-/
namespace Theory.ChargeGrowth
noncomputable section
set_option autoImplicit false
open UnsolvedTargets AdSCharges
open scoped Classical

variable {B : ℕ → Type*} {Q : ∀ N, B N → QuantumNumbers}
  {N : ℕ} {δ : ℝ} {ρ : QuantumNumbers → ℂ}

theorem complex_square (z : ℂ) : (↑(‖z‖^2):ℂ) = z * star z := by
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem unit_phase {z : ℂ} (h : ‖z‖ = 1) : z * star z = 1 := by
  rw [← complex_square,h]
  norm_num

theorem wave_star (x : Grid N) (q : QuantumNumbers) :
    star (wave x q) = wave x (-q) := by
  have e := unit_phase (wave_norm x q)
  apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one e)
  rw [e,wave_pair,sub_self]
  simp [wave]

def power (f : localFinite Q) (n : 2 ≤ N) (b : 0 < δ) (ρ : QuantumNumbers → ℂ) :=
  ∑ x : Grid N, ‖sample f n b ρ x‖^2

theorem parseval_members (f : localFinite Q) (n : 2 ≤ N) (b : 0 < δ)
    (d : δ ≤ 1) (p : ∀ q, ‖ρ q‖ = 1) :
    power f n b ρ = (cost N:ℝ) * ∑ v ∈ members f n b, (mult Q N (Q N v):ℝ) := by
  have e (x : Grid N) : star (sample f n b ρ x) =
      ∑ v ∈ members f n b, wave x (-(Q N v)) * star (ρ (Q N v)) := by
    simp only [sample,star_sum,star_mul,wave_star]
  apply Complex.ofReal_injective
  simp only [power,Complex.ofReal_sum,complex_square,e,Complex.ofReal_mul,
    Complex.ofReal_natCast,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [← Finset.sum_mul,reconstruct f n b d ρ ((mem_members _ _ _ _).mp hv)]
  have j := unit_phase (p (Q N v))
  calc
    _ = (cost N:ℂ) * mult Q N (Q N v) * (ρ (Q N v) * star (ρ (Q N v))) := by ring
    _ = _ := by rw [j,mul_one]

def support (f : localFinite Q) (n : 2 ≤ N) (b : 0 < δ) :=
  (members f n b).image (Q N)

theorem on_support (f : localFinite Q) (n : 2 ≤ N) (b : 0 < δ)
    {q : QuantumNumbers} (v : q ∈ support f n b) : window N δ q := by
  obtain ⟨u,h,rfl⟩ := Finset.mem_image.mp v
  exact (mem_members _ _ _ _).mp h

theorem sum_mult (f : localFinite Q) (n : 2 ≤ N) (b : 0 < δ) :
    ∑ q ∈ support f n b, (mult Q N q:ℝ) = count Q N δ := by
  rw [← card_members f n b]
  norm_cast
  exact (Finset.sum_congr rfl fun q h => sector_card f n b (on_support f n b h)).trans
    (Finset.card_eq_sum_card_image (Q N) (members f n b)).symm

theorem parseval (f : localFinite Q) (n : 2 ≤ N) (b : 0 < δ)
    (d : δ ≤ 1) (p : ∀ q, ‖ρ q‖ = 1) :
    power f n b ρ = (cost N:ℝ) * ∑ q ∈ support f n b, (mult Q N q:ℝ)^2 := by
  rw [parseval_members f n b d p]
  congr 1
  have maps : ∀ v ∈ members f n b, Q N v ∈ support f n b :=
    fun _ h => Finset.mem_image_of_mem _ h
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  refine Finset.sum_congr rfl fun q h => ?_
  rw [sq,sector_card f n b (on_support f n b h),← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [(Finset.mem_filter.mp hv).2,sector_card f n b (on_support f n b h)]

theorem power_bounds (f : localFinite Q) (n : 2 ≤ N) (b : 0 < δ)
    (d : δ ≤ 1) (p : ∀ q, ‖ρ q‖ = 1) :
    (count Q N δ:ℝ)^2 ≤ power f n b ρ ∧
      power f n b ρ ≤ (cost N:ℝ)*(count Q N δ:ℝ)^2 := by
  constructor
  · have r : (support f n b).card ≤ cost N := by
      rw [← card_box]
      exact Finset.card_le_card fun _ h => inside n d (on_support f n b h)
    rw [parseval f n b d p,← sum_mult f n b]
    exact sq_sum_le_card_mul_sum_sq.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast r) (by positivity))
  rw [power,← grid_card,← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (bounded_sample f n b p x) _

end
end Theory.ChargeGrowth
