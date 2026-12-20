import math.DropletVacancyField

/-!
# Normalized far-field amplitude on the one-vacancy space

The kets are orthogonal after the common displacement has been
removed. The full-plane Gaussian rule fixes the diagonal powers.
As usual, the amplitude into a missing final state is set to zero.
-/
namespace Theory.Droplet.Vacancy
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {N k j q : ℕ}

def pairing (x y v : H) := ⟪y,v⟫_ℂ / ((‖x‖:ℂ) * (‖y‖:ℂ))

def transition (P : Hole N →ₗ[ℂ] H) (k q : ℕ) :=
  pairing (P (column N k)) (P (column N (k-q))) (P (observable N q (column N k)))

def reading (N k q : ℕ) :=
  pairing (project N (column N k)) (project N (column N (k-q)))
    (field N q (project N (column N k)))

def magnitude (N k q : ℕ) :=
  Real.sqrt (weight N (k-q)) / (Real.sqrt (weight N k) * Real.sqrt (Cell.centered N q))

theorem pairing_multiple (x y : H) (c : ℂ) :
    pairing x y (c • y) = c * ((‖y‖:ℂ) / (‖x‖:ℂ)) := by
  rw [pairing,inner_smul_right,inner_self_eq_norm_sq_to_K]
  change c * (‖y‖:ℂ)^2 / _ = _
  by_cases h : (‖y‖:ℂ) = 0
  · simp [h]
  field_simp

theorem transition_eq {P : Hole N →ₗ[ℂ] H} (i : Isometric P) (n : 0 < N)
    (h : k ≤ N) (d : q ≤ k) :
    transition P k q = harmonic N q * (magnitude N k q:ℂ) := by
  have f (j : ℕ) (v : j ≤ N) : ‖P (column N j)‖ = Real.sqrt (weight N j) := by
    rw [← projection_sq v,← i.unique n j v,powers,Real.sqrt_sq (norm_nonneg _)]
  rw [transition,observable_column h d,map_smul,pairing_multiple,
    f k h,f (k-q) (by omega),magnitude,unit]
  push_cast
  ring

theorem reading_eq (h : k ≤ N) (d : q ≤ k) (u : 2 ≤ q) :
    reading N k q = harmonic N q * (magnitude N k q:ℂ) := by
  have n : 0 < N := by omega
  rw [← transition_eq (isometric n) n h d,reading,transition,descends u]

theorem unique {P : Hole N →ₗ[ℂ] H} (i : Isometric P)
    (h : k ≤ N) (d : q ≤ k) (u : 2 ≤ q) :
    transition P k q = reading N k q := by
  rw [transition_eq i (by omega) h d,reading_eq h d u]

theorem selection (h : k ≤ N) (d : q ≤ k) (u : 2 ≤ q) (b : j ≤ N) (v : j ≠ k-q) :
    ⟪project N (column N j),field N q (project N (column N k))⟫_ℂ = 0 := by
  rw [field_column u h d,inner_smul_right,projected b,projected (by omega : k-q ≤ N),
    mode_orthogonal v,mul_zero]

theorem magnitude_sq (h : k ≤ N) (d : q ≤ k) (u : 2 ≤ q) :
    magnitude N k q ^ 2 = weight N (k-q) / (weight N k * Cell.centered N q) := by
  rw [magnitude,div_pow,mul_pow,Real.sq_sqrt (weight_nonneg (by omega : k-q ≤ N)),
    Real.sq_sqrt (weight_nonneg h),Real.sq_sqrt (Cell.positive u (d.trans h)).le]

end
end Theory.Droplet.Vacancy
