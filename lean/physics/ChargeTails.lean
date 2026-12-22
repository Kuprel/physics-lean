import physics.ChargeTilts

/-!
# A finite-rank bound for all states outside the five-charge window

There are ten one-sided tails. Their costs are bounded at the same
rank by positive partition sums at ten displaced chemical potentials.
No probabilistic independence is assumed.
-/
namespace Theory.ChargeGrowth
noncomputable section
set_option autoImplicit false
open UnsolvedTargets AdSCharges Set Filter Real
open scoped Classical

variable {B : ℕ → Type*} {Q : ∀ N, B N → QuantumNumbers}
  {N : ℕ} {q : QuantumNumbers} {a : Potential} {δ h C : ℝ}

def wings (a : Potential) (N : ℕ) (q : QuantumNumbers) (h : ℝ) :=
  ∑ i, (growth (bias a N q + h * offset N q i) N +
    growth (bias a N q + (-h) * offset N q i) N)

theorem wings_pos (a : Potential) (N : ℕ) (q : QuantumNumbers) (h : ℝ) :
    0 ≤ wings a N q h := Finset.sum_nonneg fun _ _ =>
  add_nonneg (growth_pos _ _).le (growth_pos _ _).le

theorem tail (a : Potential) (k : 0 < h) (b : ¬window N δ q) :
    growth (bias a N q) N ≤ growth (-(h*δ)) N * wings a N q h := by
  unfold window at b
  push Not at b
  obtain ⟨i,u⟩ := b
  change δ < |offset N q i| at u
  unfold wings
  have d := Finset.single_le_sum (s := Finset.univ) (f := fun j =>
      growth (bias a N q + h * offset N q j) N +
        growth (bias a N q + (-h) * offset N q j) N)
    (fun _ _ => add_nonneg (growth_pos _ _).le (growth_pos _ _).le) (Finset.mem_univ i)
  rcases le_total 0 (offset N q i) with l|l
  · rw [abs_of_nonneg l] at u
    apply le_trans _ (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (growth_pos _ _).le).trans d) (growth_pos _ _).le)
    rw [← growth_add]
    exact growth_le (by linarith only [mul_lt_mul_of_pos_left u k]) _
  rw [abs_of_nonpos l] at u
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (growth_pos _ _).le).trans d) (growth_pos _ _).le)
  rw [← growth_add]
  exact growth_le (by linarith only [mul_lt_mul_of_pos_left u k]) _

theorem wings_le {s : Finset (B N)}
    (p : ∀ i, shiftSum Q a i h s ≤ C ∧ shiftSum Q a i (-h) s ≤ C) :
    ∑ v ∈ s, wings a N (Q N v) h ≤ 10 * C := by
  unfold wings
  rw [Finset.sum_comm]
  apply (Finset.sum_le_sum (g := fun _ => C+C) ?_).trans
  · simp
    linarith
  intro i _
  rw [Finset.sum_add_distrib]
  exact add_le_add (p i).1 (p i).2

theorem split_budget (f : localFinite Q) (n : 2 ≤ N) (b : 0 < δ) (k : 0 < h)
    {s : Finset (B N)} (p : ∀ i, shiftSum Q a i h s ≤ C ∧ shiftSum Q a i (-h) s ≤ C) :
    partition Q a s ≤ (count Q N δ:ℝ) * growth (size a * δ) N +
      growth (-(h*δ)) N * (10*C) := by
  have c : ∑ v ∈ s, (if window N δ (Q N v) then growth (size a * δ) N else 0) ≤
      (count Q N δ:ℝ) * growth (size a * δ) N := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,← card_members f n b]
    apply mul_le_mul_of_nonneg_right _ (growth_pos _ _).le
    exact_mod_cast Finset.card_le_card (show s.filter (fun v => window N δ (Q N v)) ⊆
      members f n b from fun v hv => (mem_members _ _ _ _).mpr (Finset.mem_filter.mp hv).2)
  apply le_trans _ (add_le_add c (mul_le_mul_of_nonneg_left (wings_le p) (growth_pos _ _).le))
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  split
  next w =>
    exact le_add_of_le_of_nonneg (growth_le (abs_le.mp (bias_bound a w)).2 N)
      (mul_nonneg (growth_pos _ _).le (wings_pos _ _ _ _))
  next w =>
    rw [zero_add]
    exact tail a k w

end
end Theory.ChargeGrowth
