import math.DropletVacancySignal

/-!
# Sequences of emissions from a single vacancy

Apply the normalized fields in list order. Their product acts on a
charge eigenstate by shifting its charge by the sum of the orders
and multiplying the individual harmonic coefficients. Only the
two endpoints enter the final normalization.
-/
namespace Theory.Droplet.Vacancy
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

variable {N k : ℕ} {w : List ℕ}

def cascade (N : ℕ) : List ℕ → Module.End ℂ Cell.Space
  | [] => 1
  | q :: w => cascade N w * field N q

def response (N : ℕ) (w : List ℕ) :=
  (w.map (harmonic N)).prod / (w.map (unit N)).prod

def sequence (N k : ℕ) (w : List ℕ) :=
  pairing (project N (column N k)) (project N (column N (k-w.sum)))
    (cascade N w (project N (column N k)))

theorem single (N k q : ℕ) : sequence N k [q] = reading N k q := by
  simp [sequence,reading,cascade]

theorem cascade_column (h : k ≤ N) (d : w.sum ≤ k) (u : ∀ j ∈ w, 2 ≤ j) :
    cascade N w (project N (column N k)) =
      response N w • project N (column N (k-w.sum)) := by
  induction w generalizing k with
  | nil => simp [cascade,response]
  | cons q w ih =>
    rw [List.sum_cons] at d
    have a : q ≤ k := by omega
    have e : response N (q :: w) = harmonic N q / unit N q * response N w := by
      rw [response,response,List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,
        mul_div_mul_comm]
    rw [cascade,Module.End.mul_apply,field_column (u q (by simp)) h a,map_smul,
      ih (by omega) (by omega) (fun j b => u j (by simp [b])),
      smul_smul,e,List.sum_cons,Nat.sub_sub]

theorem projected_norm (h : k ≤ N) :
    ‖project N (column N k)‖ = Real.sqrt (weight N k) := by
  rw [← projection_sq h,powers,Real.sqrt_sq (norm_nonneg _)]

theorem sequence_eq (h : k ≤ N) (d : w.sum ≤ k) (u : ∀ j ∈ w, 2 ≤ j) :
    sequence N k w = response N w *
      ((Real.sqrt (weight N (k-w.sum)) / Real.sqrt (weight N k) : ℝ) : ℂ) := by
  rw [sequence,cascade_column h d u,pairing_multiple,projected_norm h,
    projected_norm (by omega : k-w.sum ≤ N),Complex.ofReal_div]

theorem sequence_power (h : k ≤ N) (d : w.sum ≤ k) (u : ∀ j ∈ w, 2 ≤ j) :
    ‖sequence N k w‖^2 =
      ‖response N w‖^2 * (weight N (k-w.sum) / weight N k) := by
  rw [sequence_eq h d u,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    div_pow,Real.sq_sqrt (weight_nonneg (by omega : k-w.sum ≤ N)),Real.sq_sqrt (weight_nonneg h)]

theorem same_total {v : List ℕ} (h : k ≤ N) (d : w.sum ≤ k)
    (u : ∀ j ∈ w, 2 ≤ j) (a : ∀ j ∈ v, 2 ≤ j) (e : w.sum = v.sum) :
    response N w * sequence N k v = response N v * sequence N k w := by
  rw [sequence_eq h d u,sequence_eq h (e ▸ d : v.sum ≤ k) a,e]
  ring

end
end Theory.Droplet.Vacancy
