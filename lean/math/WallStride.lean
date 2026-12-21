import math.WallBessel

/-!
# A sharp large-row bound for one odd detector

Use each translated detector twice, first against the original
target and then against a weighted difference of two translates.
A telescoping estimate for positive parts costs at most one Nth of
the full signal at the endpoint.
-/
namespace Theory.WallBessel
noncomputable section
set_option autoImplicit false

open Finset

variable {N : ℕ} {b q V S D : ℝ} {A : ℕ → ℝ}

theorem endpoint (p : 0 < N)
    (a : ∑ i : Fin N, (pos (A (i.val+1)))^2 ≤ b*V) :
    ∃ i : Fin N, (pos (A (i.val+1)))^2 ≤ b*V/N := by
  by_contra! h
  have z : (∑ _i : Fin N, b*V/(N:ℝ)) < ∑ i : Fin N, (pos (A (i.val+1)))^2 :=
    sum_lt_sum_of_nonempty ⟨⟨0,p⟩,mem_univ _⟩ (fun i _ => h i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)] at z
  exact not_lt_of_ge a z

theorem control (a : 0 ≤ q) (e : q ≤ 1) (A : ℕ → ℝ) {i : ℕ} (v : i ≤ N) :
    (1-q^2)*((pos (A 0))^2 - (pos (A i))^2) ≤
      ∑ j : Fin N, (pos (A j.val-q*A (j.val+1)))^2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (pos (A j-q*A (j+1)))^2)]
  have z := sum_le_sum (s := range i) (fun j _ => pos_step a e (A j) (A (j+1)))
  rw [← mul_sum,sum_range_sub' (fun j => (pos (A j))^2)] at z
  exact z.trans (sum_le_sum_of_subset_of_nonneg (range_mono v) (fun _ _ _ => sq_nonneg _))

theorem trial (n : 0 < N) (p : 0 < b) (a : 0 ≤ q) (e : q ≤ 1)
    (u : ∑ i : Fin N, (pos (A (i.val+1)))^2 ≤ b*V)
    (v : ∑ i : Fin N, (pos (A i.val-q*A (i.val+1)))^2 ≤ b*S) :
    (1-q^2)*(2*A 0-b-V/N) ≤ S := by
  obtain ⟨i,w⟩ := endpoint n u
  have t := (control a e A i.isLt).trans v
  have z : b*(2*A 0-b) ≤ (pos (A 0))^2 := by
    linarith only [sq_nonneg (pos (A 0)-b),mul_le_mul_of_nonneg_left (le_pos (A 0)) p.le]
  have r : 0 ≤ 1-q^2 := by nlinarith
  apply le_of_mul_le_mul_left _ p
  rw [mul_left_comm b, mul_sub,← mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub z w) r).trans t

def Limit (V D S : ℝ) : Prop :=
  ∀ q : ℝ, 0 ≤ q → q ≤ 1 → (1-q^2)*S ≤ (1-q)^2*V + q*D

theorem Limit.square (h : Limit V D S) (p : 0 < V) (s : 0 ≤ S) :
    S^2 ≤ V*D := by
  have m : 0 < V+S := by positivity
  have k := h (V/(V+S)) (by positivity) (div_le_one_of_le₀ (by linarith) m.le)
  field_simp at k
  apply le_of_mul_le_mul_left _ m
  linarith only [k]

theorem Limit.ellipse (h : Limit V D S) (p : 0 < V) (s : 0 ≤ S)
    (d : 0 ≤ D) (a : D ≤ 2*V) :
    S^2 + (V-D/2)^2 ≤ V^2 := by
  have m : 0 < V+S := by positivity
  have k := h ((V-D/2)/(V+S)) (div_nonneg (by linarith) m.le)
    (div_le_one_of_le₀ (by linarith) m.le)
  field_simp at k
  apply le_of_mul_le_mul_left _ m
  linarith only [k]

end
end Theory.WallBessel
