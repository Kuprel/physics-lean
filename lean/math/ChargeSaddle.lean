import math.ChargeTails

/-!
# From a signed lower bound and ten unsigned tilts to U31

The lower bound allows arbitrary phases or cancellations. The estimates
away from the central potential must use positive terms. All bounds are
on the original basis, and can be given directly on finite partial sums.
-/
namespace Theory.ChargeGrowth
noncomputable section
set_option autoImplicit false
open UnsolvedTargets AdSCharges Set Filter Real

variable {B : ℕ → Type*} {Q : ∀ N, B N → QuantumNumbers}
  {a : Potential} {ρ : ∀ N, B N → ℂ} {δ h ε : ℝ}

def indexLower (Q : ∀ N, B N → QuantumNumbers) (a : Potential) (ρ : ∀ N, B N → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∃ s : Finset (B N),
    growth (entropy-ε) N < ‖index Q a (ρ N) s‖

def centerUpper (Q : ∀ N, B N → QuantumNumbers) (a : Potential) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ s : Finset (B N),
    partition Q a s < growth (entropy+ε) N

def tiltUpper (Q : ∀ N, B N → QuantumNumbers) (a : Potential) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ h : ℝ, 0 < h ∧ ∀ᶠ N in atTop, ∀ s : Finset (B N), ∀ i,
    shiftSum Q a i h s ≤ growth (entropy+h*δ/2) N ∧
    shiftSum Q a i (-h) s ≤ growth (entropy+h*δ/2) N

theorem ten (e : 0 < ε) : ∀ᶠ N in atTop, 10 < growth ε N := by
  filter_upwards [cheap e,eventually_ge_atTop 1] with N h n
  have v : 10 ≤ cost N := le_trans (by decide : 10 ≤ (10*1^2+1)^5)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left n 2)) _) _)
  exact lt_of_le_of_lt (by exact_mod_cast v) h

theorem tail_rate (b : 0 < δ) (p : 0 < h) :
    ∀ᶠ N in atTop, growth (-(h*δ)) N * (10*growth (entropy+h*δ/2) N) ≤
      growth (entropy-h*δ/4) N := by
  filter_upwards [ten (by positivity : 0 < h*δ/4)] with N u
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right u.le (growth_pos _ _).le) (growth_pos _ _).le)
  rw [← growth_add,← growth_add]
  exact growth_le (by linarith) _

theorem entropy_upper (f : localFinite Q) (u : centerUpper Q a) (e : 0 < ε)
    (b : 0 < δ) (l : size a * δ ≤ ε/2) :
    ∀ᶠ N in atTop, (count Q N δ:ℝ) < growth (entropy+ε) N := by
  filter_upwards [u (ε/2) (half_pos e),eventually_ge_atTop 2] with N c n
  apply lt_of_mul_lt_mul_right _ (growth_pos (-(size a * δ)) N).le
  rw [← growth_add]
  have t := growth_le (show entropy+ε/2 ≤ entropy+ε + -(size a * δ) by linarith) N
  rw [← card_members f n b,← nsmul_eq_mul,← Finset.sum_const]
  exact (Finset.sum_le_sum fun v hv => growth_le
    (abs_le.mp (bias_bound a ((mem_members f n b v).mp hv))).1 _).trans_lt
      ((c _).trans_le t)

theorem entropy_lower (f : localFinite Q) (p : ∀ N v, ‖ρ N v‖ ≤ 1)
    (l : indexLower Q a ρ) (u : tiltUpper Q a) (e : 0 < ε)
    (b : 0 < δ) (r : size a * δ ≤ ε/2) :
    ∀ᶠ N in atTop, growth (entropy-ε) N < (count Q N δ:ℝ) := by
  obtain ⟨h,k,w⟩ := u δ b
  let c := min (ε/4) (h*δ/8)
  have y : 0 < c := lt_min (by positivity) (by positivity)
  have a₁ : entropy-ε+size a*δ ≤ entropy-2*c := by
    linarith only [r,show c ≤ ε/4 from min_le_left _ _]
  have a₂ : entropy-h*δ/4 ≤ entropy-2*c := by
    linarith only [show c ≤ h*δ/8 from min_le_right _ _]
  filter_upwards [eventually_ge_atTop 2,w,tail_rate b k,l c y,double (entropy-2*c) y]
    with N n t q j d
  obtain ⟨s,v⟩ := j
  by_contra! m
  have z := mul_le_mul_of_nonneg_right m (growth_pos (size a * δ) N).le
  rw [← growth_add] at z
  rw [show entropy-2*c+c = entropy-c by ring] at d
  have m₀ := v.trans_le ((index_bound (p N) s).trans (split_budget f n b k (t s)))
  exact (not_lt_of_ge (add_le_add (z.trans (growth_le a₁ N)) (q.trans (growth_le a₂ N))))
    (d.trans m₀)

theorem from_tilts (f : localFinite Q) (p : ∀ N v, ‖ρ N v‖ ≤ 1)
    (l : indexLower Q a ρ) (u : centerUpper Q a) (v : tiltUpper Q a) :
    adsBlackHoleDegeneracy Q := by
  rw [counting]
  refine ⟨f,fun ε e => ?_⟩
  have y := size_nonneg a
  have z : 0 < size a + 1 := by positivity
  refine ⟨(ε/2)/(size a+1),by positivity,fun δ b => ?_⟩
  have r : size a * δ ≤ ε/2 := by linarith only [(lt_div_iff₀ z).mp b.2,b.1]
  exact (entropy_lower f p l v e b.1 r).and (entropy_upper f u e b.1 r)

end
end Theory.ChargeGrowth
