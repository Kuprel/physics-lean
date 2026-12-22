import math.ChargeFourier
import physics.ChargeSectors

/-!
# Recover each charge multiplicity from a signed Fourier table

The phase is constant on each joint eigenspace. Its value can change
from one charge to the next. This hypothesis is essential to recover
unsigned multiplicities if the underlying measurements include signs.
-/
namespace Theory.ChargeGrowth
noncomputable section
set_option autoImplicit false
open UnsolvedTargets AdSCharges
open scoped Classical

variable {B : ℕ → Type*} {Q : ∀ N, B N → QuantumNumbers}
  {N : ℕ} {δ : ℝ} {q : QuantumNumbers} {ρ : QuantumNumbers → ℂ}

def sample (f : localFinite Q) (n : 2 ≤ N) (b : 0 < δ) (ρ : QuantumNumbers → ℂ)
    (x : Grid N) := ∑ v ∈ members f n b, ρ (Q N v) * wave x (Q N v)

theorem bounded_sample (f : localFinite Q) (n : 2 ≤ N) (b : 0 < δ)
    (p : ∀ q, ‖ρ q‖ = 1) (x : Grid N) :
    ‖sample f n b ρ x‖ ≤ count Q N δ := by
  apply (norm_sum_le _ _).trans
  simp [wave_norm,p,card_members]

theorem reconstruct (f : localFinite Q) (n : 2 ≤ N) (b : 0 < δ) (d : δ ≤ 1)
    (ρ : QuantumNumbers → ℂ) (w : window N δ q) :
    ∑ x : Grid N, sample f n b ρ x * wave x (-q) =
      (mult Q N q:ℂ) * (ρ q * cost N) := by
  unfold sample
  simp only [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  rw [sector_card f n b w,← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter]
  refine Finset.sum_congr rfl fun v hv => ?_
  have m := inside n d ((mem_members f n b v).mp hv)
  rw [← Finset.mul_sum,wave_sum m (inside n d w)]
  by_cases e : Q N v = q
  · simp [e]
  simp [e]

theorem sampled_sector (f : localFinite Q) (n : 2 ≤ N) (b : 0 < δ) (d : δ ≤ 1)
    (p : ∀ q, ‖ρ q‖ = 1) (w : window N δ q) :
    ∃ x, (mult Q N q:ℝ) ≤ ‖sample f n b ρ x‖ := by
  by_contra! m
  have e := congrArg norm (reconstruct f n b d ρ w)
  rw [norm_mul,norm_mul,p,one_mul,Complex.norm_natCast,Complex.norm_natCast] at e
  have r := norm_sum_le Finset.univ (fun x : Grid N => sample f n b ρ x * wave x (-q))
  rw [e] at r
  have y : ∑ x : Grid N, ‖sample f n b ρ x * wave x (-q)‖ <
      ∑ _x : Grid N, (mult Q N q:ℝ) := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ => ?_
    rw [norm_mul,wave_norm,mul_one]
    exact m x
  rw [Finset.sum_const,Finset.card_univ,grid_card,nsmul_eq_mul,mul_comm] at y
  exact (not_lt_of_ge r) y

theorem sampled_count (f : localFinite Q) (n : 2 ≤ N) (b : 0 < δ) (d : δ ≤ 1)
    (p : ∀ q, ‖ρ q‖ = 1) :
    ∃ x, (count Q N δ:ℝ) ≤ cost N * ‖sample f n b ρ x‖ := by
  by_cases e : 0 < count Q N δ
  · obtain ⟨q,w,h⟩ := peak f n b d e
    obtain ⟨x,z⟩ := sampled_sector f n b d p w
    exact ⟨x,le_trans (by exact_mod_cast h) (mul_le_mul_of_nonneg_left z
      (Nat.cast_nonneg (cost N)))⟩
  rw [Nat.eq_zero_of_not_pos e,Nat.cast_zero]
  exact ⟨0,by positivity⟩

end
end Theory.ChargeGrowth
