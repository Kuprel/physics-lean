import physics.ChargeParseval

/-!
# A phase independent entropy test

The Euclidean norm of the whole finite table has the same exponential
rate as the count. The sample phase can depend arbitrarily on rank and
joint charge. All five fugacities range independently over the grid.
-/
namespace Theory.ChargeGrowth
noncomputable section
set_option autoImplicit false
open UnsolvedTargets AdSCharges Set Filter Real

variable {B : ℕ → Type*} {Q : ∀ N, B N → QuantumNumbers}
  {N : ℕ} {δ : ℝ} {ρ : QuantumNumbers → ℂ}

theorem best_sample (f : localFinite Q) (n : 2 ≤ N) (b : 0 < δ) (d : δ ≤ 1)
    (p : ∀ q, ‖ρ q‖ = 1) :
    ∃ x, (count Q N δ:ℝ) ≤ √(cost N:ℝ) * ‖sample f n b ρ x‖ := by
  obtain ⟨x,_,m⟩ := Finset.exists_max_image Finset.univ
    (fun x : Grid N => ‖sample f n b ρ x‖) Finset.univ_nonempty
  refine ⟨x,?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
  apply (power_bounds f n b d p).1.trans
  rw [← grid_card,← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun y hy => pow_le_pow_left₀ (norm_nonneg _) (m y hy) _

def signal (f : localFinite Q) (phase : ℕ → QuantumNumbers → ℂ) (N : ℕ) (δ : ℝ) :=
  if n : 2 ≤ N then if b : 0 < δ then √(power f n b (phase N)) else 0 else 0

theorem signal_bounds (f : localFinite Q) (n : 2 ≤ N) (b : 0 < δ) (d : δ ≤ 1)
    {phase : ℕ → QuantumNumbers → ℂ} (p : ∀ q, ‖phase N q‖ = 1) :
    (count Q N δ:ℝ) ≤ signal f phase N δ ∧
      signal f phase N δ ≤ cost N * (count Q N δ:ℝ) := by
  rw [signal,dite_eq_left n,dite_eq_left b]
  obtain ⟨x,y⟩ := power_bounds f n b d p
  refine ⟨le_sqrt_of_sq_le x,sqrt_le_iff.mpr ⟨by positivity,y.trans ?_⟩⟩
  rw [mul_pow]
  have c : 1 ≤ (cost N:ℝ) := by exact_mod_cast cost_pos N
  exact mul_le_mul_of_nonneg_right (by nlinarith only [c]) (sq_nonneg _)

theorem same_rate {c d : ℕ → ℝ → ℝ}
    (h : ∀ N, 2 ≤ N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → c N δ ≤ d N δ ∧ d N δ ≤ cost N * c N δ) :
    law c ↔ law d := by
  constructor
  · intro u ε e
    obtain ⟨w,v,j⟩ := u (ε/2) (half_pos e)
    refine ⟨min w 1,lt_min v one_pos,fun δ x => ?_⟩
    obtain ⟨m,k⟩ := lt_min_iff.mp x.2
    filter_upwards [j δ ⟨x.1,m⟩,cheap (half_pos e),eventually_ge_atTop 2] with N l g n
    obtain ⟨r,t⟩ := h N n δ x.1 k.le
    refine ⟨(growth_le (by linarith) _).trans_lt (l.1.trans_le r),t.trans_lt ?_⟩
    have a := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos g.le l.2
      ((growth_pos _ _).trans l.1).le (growth_pos _ _)
    rwa [← growth_add,show ε/2+(entropy+ε/2) = entropy+ε by ring] at a
  intro u ε e
  obtain ⟨w,v,j⟩ := u (ε/2) (half_pos e)
  refine ⟨min w 1,lt_min v one_pos,fun δ x => ?_⟩
  obtain ⟨m,k⟩ := lt_min_iff.mp x.2
  filter_upwards [j δ ⟨x.1,m⟩,cheap (half_pos e),eventually_ge_atTop 2] with N l g n
  obtain ⟨r,t⟩ := h N n δ x.1 k.le
  refine ⟨?_,(r.trans_lt l.2).trans_le (growth_le (by linarith) _)⟩
  by_contra! a
  apply l.1.not_ge
  apply t.trans
  apply (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)).trans
  rw [show entropy-ε/2 = ε/2+(entropy-ε) by ring,growth_add]
  exact mul_le_mul_of_nonneg_right g.le (growth_pos _ _).le

theorem fourier_criterion (phase : ℕ → QuantumNumbers → ℂ) (p : ∀ N q, ‖phase N q‖ = 1) :
    adsBlackHoleDegeneracy Q ↔ ∃ f : localFinite Q, law (signal f phase) := by
  rw [counting]
  have e (f : localFinite Q) : law (fun N δ => (count Q N δ:ℝ)) ↔ law (signal f phase) :=
    same_rate fun N n _ b d => signal_bounds f n b d (p N)
  exact ⟨fun h => ⟨h.1,(e h.1).mp h.2⟩,fun ⟨f,l⟩ => ⟨f,(e f).mpr l⟩⟩

end
end Theory.ChargeGrowth
