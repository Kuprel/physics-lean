import math.Thermal

/-!
# A partial result for Erdős problem 261

The specialization of the bosonic occupation formula at log 2 gives both
the total series and its tails. Subtracting tails characterizes all
representations by the entire block of m terms immediately after n.
This recovers the known family of Borwein and Loring (1990).
The argument leaves arbitrary sets of indices open.
-/

namespace Erdos261Block

open Real Finset
noncomputable section

def term (n : ℕ) : ℝ := (n : ℝ) / 2 ^ n

private theorem weight (n : ℕ) :
    Theory.Thermal.modeWeight (Real.log 2) n = 1 / (2 * 2 ^ n) := by
  rw [Theory.Thermal.modeWeight, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2),
    inv_pow]
  field_simp
  ring

theorem total : HasSum term 2 := by
  have a := (Theory.Thermal.mode_sums (Real.log_pos (by norm_num : (1:ℝ) < 2))).2.mul_left 2
  rw [Real.exp_log (by norm_num : (0:ℝ) < 2)] at a
  norm_num at a
  have e : term = fun i : ℕ => 2 * ((i : ℝ) * Theory.Thermal.modeWeight (Real.log 2) i) := by
    funext i
    rw [term, weight]
    field_simp
  rw [e]
  exact a

def tailMass (n : ℕ) : ℝ := ((n:ℝ) + 2) / 2^n

theorem tail (n : ℕ) :
    HasSum (fun j : ℕ => term (j + (n+1))) (tailMass n) := by
  have b := (Theory.Thermal.mode_sums (Real.log_pos (by norm_num : (1:ℝ) < 2))).1
  have a := (total.add (b.mul_left (2 * ((n:ℝ) + 1)))).mul_left ((2:ℝ)^(n+1))⁻¹
  have e : (fun j : ℕ => term (j + (n+1))) =
      (fun i => ((2:ℝ)^(n+1))⁻¹ * (term i +
        2 * ((n:ℝ)+1) * Theory.Thermal.modeWeight (Real.log 2) i)) := by
    funext i
    simp only [term, weight, Nat.cast_add, Nat.cast_one, pow_add, pow_succ]
    field_simp
  have e' : tailMass n = ((2:ℝ)^(n+1))⁻¹ * (2 + 2 * ((n:ℝ)+1) * 1) := by
    rw [tailMass, pow_succ]
    field_simp
    ring
  rw [e, e']
  exact a

theorem split (n m : ℕ) :
    tailMass (n+m) + (∑ j ∈ range m, term (j + (n+1))) = tailMass n := by
  have b : HasSum (fun j => term (j + m + (n+1))) (tailMass (n+m)) := by
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using tail (n+m)
  exact ((hasSum_nat_add_iff (f := fun j => term (j + (n+1))) m).mp b).unique (tail n)

/-- A complete block works exactly at these starting points. -/
theorem consecutive_iff (n m : ℕ) :
    term n = (∑ j ∈ range m, term (j + (n+1))) ↔ n + m + 2 = 2^(m+1) := by
  have h := split n m
  rw [show (∑ j ∈ range m, term (j + (n+1))) = tailMass n - tailMass (n+m) by linarith]
  have hcast : n + m + 2 = 2^(m+1) ↔ (n:ℝ) + (m:ℝ) + 2 = 2^(m+1) := by
    norm_cast
  rw [hcast]
  unfold term tailMass
  rw [Nat.cast_add, pow_add, pow_succ]
  field_simp
  constructor <;> intro h₁ <;> linarith

theorem rational_consecutive_iff (n m : ℕ) :
    (n:ℚ)/2^n = (∑ j ∈ range m, ((j + (n+1) : ℕ) : ℚ)/2^(j + (n+1))) ↔
      n + m + 2 = 2^(m+1) := by
  have h := consecutive_iff n m
  unfold term at h
  rw [← Rat.cast_inj (α := ℝ)]
  push_cast
  push_cast at h
  exact h

/-- The indices are distinct, greater than n and at least two in number. -/
theorem finite_family {m : ℕ} (hm : 2 ≤ m) :
    let n := 2^(m+1) - m - 2
    0 < n ∧ ∃ a : Fin m → ℕ, Function.Injective a ∧ (∀ i, n < a i) ∧
      (n:ℚ)/2^n = ∑ i, (a i : ℚ)/2^(a i) := by
  intro n
  have hb : m + 3 ≤ 2^(m+1) := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m _ ih => rw [pow_succ]; omega
  have hn : n + m + 2 = 2^(m+1) := by unfold n; omega
  refine ⟨by unfold n; omega, fun i => i.val + (n+1), ?_, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    exact Nat.add_right_cancel hij
  · intro i
    dsimp
    omega
  · have h := (rational_consecutive_iff n m).mpr hn
    rw [← Fin.sum_univ_eq_sum_range] at h
    exact h

end
end Erdos261Block

#print axioms Erdos261Block.rational_consecutive_iff
#print axioms Erdos261Block.finite_family
