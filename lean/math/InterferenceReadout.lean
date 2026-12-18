import math.BornEnsemble

/-!
# Recovering a complex amplitude from binary Born measurements

Use the two amplitudes (z + r, 1) with three known reference offsets.
The second outcome is never dark. Taking its reciprocal recovers
the squared distance to each reference, up to an additive constant.
-/
namespace Theory.InterferenceReadout
noncomputable section
open BranchEntropy BranchEntropy.Born Complex

def reference : Fin 3 → ℂ := ![0, 1, I]

def amplitudes (z : ℂ) (r : Fin 3) : Matrix Unit Bool ℂ :=
  Matrix.of fun _ b => if b then z + reference r else 1

def read (z : ℂ) (r : Fin 3) : Bool → ℝ :=
  prob (amplitudes z r)

theorem weight_eq_sum (z : ℂ) (r : Fin 3) :
    weight (amplitudes z r) = normSq (z + reference r) + 1 := by
  simp [weight_eq,amplitudes,normSq_eq_norm_sq]

theorem positive (z : ℂ) (r : Fin 3) : 0 < weight (amplitudes z r) := by
  rw [weight_eq_sum]
  exact add_pos_of_nonneg_of_pos (normSq_nonneg _) one_pos

theorem total (z : ℂ) (r : Fin 3) : ∑ b, read z r b = 1 :=
  prob_sum _ (positive z r)

theorem range (z : ℂ) (r : Fin 3) (b : Bool) : read z r b ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨prob_nonneg _ _,?_⟩
  rw [← total z r]
  exact Finset.single_le_sum (f := read z r) (fun i _ => prob_nonneg _ i)
    (Finset.mem_univ b)

theorem reference_value (z : ℂ) (r : Fin 3) :
    read z r false = (normSq (z + reference r) + 1)⁻¹ := by
  rw [read,prob,column_weight,weight_eq_sum]
  simp [amplitudes]

theorem reference_pos (z : ℂ) (r : Fin 3) : 0 < read z r false := by
  rw [reference_value]
  exact inv_pos.mpr (add_pos_of_nonneg_of_pos (normSq_nonneg _) one_pos)

def decode (p : Fin 3 → ℝ) : ℂ :=
  ⟨((p 1)⁻¹ - (p 0)⁻¹ - 1) / 2, ((p 2)⁻¹ - (p 0)⁻¹ - 1) / 2⟩

theorem recover (z : ℂ) : decode (fun r => read z r false) = z := by
  apply Complex.ext <;> simp [decode,reference_value,reference,normSq_apply] <;> ring

/-- It suffices to record the frequency of a single outcome in
each of the three settings. -/
theorem one_outcome {z w : ℂ} (h : ∀ r, read z r false = read w r false) : z = w :=
  (recover z).symm.trans ((congrArg decode (funext h)).trans (recover w))

theorem read_iff {z w : ℂ} : (∀ r b, read z r b = read w r b) ↔ z = w :=
  ⟨fun h => one_outcome fun r => h r false,by rintro rfl _ _; rfl⟩

/-- Uniform accuracy of the reconstructed signal away from a dark
reference. Both the empirical and exact probabilities are bounded below.
No assumption on how the three errors are correlated is needed. -/
theorem stable {p q : Fin 3 → ℝ} {δ ε : ℝ} (pos : 0 < δ)
    (hp : ∀ r, δ ≤ p r) (hq : ∀ r, δ ≤ q r)
    (close : ∀ r, |p r - q r| ≤ ε) :
    ‖decode p - decode q‖ ≤ 2 * (ε / δ^2) := by
  have err (r : Fin 3) : |(p r)⁻¹ - (q r)⁻¹| ≤ ε / δ^2 := by
    have x := pos.trans_le (hp r)
    have y := pos.trans_le (hq r)
    rw [inv_sub_inv x.ne' y.ne',abs_div,abs_of_pos (mul_pos x y),abs_sub_comm]
    exact div_le_div₀ ((abs_nonneg _).trans (close r)) (close r)
      (sq_pos_of_pos pos) (by rw [sq]; exact mul_le_mul (hp r) (hq r) pos.le x.le)
  apply (norm_le_abs_re_add_abs_im _).trans
  rw [sub_re,sub_im,two_mul]
  have h (i : Fin 3) : |((p i)⁻¹ - (p 0)⁻¹ - 1) / 2 -
      ((q i)⁻¹ - (q 0)⁻¹ - 1) / 2| ≤ ε / δ^2 := by
    obtain ⟨a,b⟩ := abs_le.mp (err i)
    obtain ⟨c,d⟩ := abs_le.mp (err 0)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact add_le_add (h 1) (h 2)

theorem error_bound (z : ℂ) {p : Fin 3 → ℝ} {δ ε : ℝ} (pos : 0 < δ)
    (hp : ∀ r, δ ≤ p r) (hz : ∀ r, δ ≤ read z r false)
    (close : ∀ r, |p r - read z r false| ≤ ε) :
    ‖decode p - z‖ ≤ 2 * (ε / δ^2) := by
  simpa only [recover] using stable (q := fun r => read z r false) pos hp hz close

end
end Theory.InterferenceReadout
