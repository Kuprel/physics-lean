import math.MinorVacancy
import math.DropletCellComparison

/-!
# Matrix products and vacancy sequences for any finite list of orders

The existing computation of the centered light trace norm suffices
to calibrate each factor. The matrix product itself uses the entry
calculation. At a single insertion this recovers the original
three-point observable by its definition.
-/
namespace Theory.Giant.Sea.FiniteRank
noncomputable section
set_option autoImplicit false
open MatrixOscillator Droplet CompletedFock

variable {N k q : ℕ} {w : List ℕ}

theorem same_center (N : ℕ) : Minor.center N = MatrixOscillator.center N := by
  have t : Minor.trace N = powerTrace N 1 := by
    rw [powerTrace,pow_one]
    rfl
  rw [Minor.center,Minor.shift,Minor.mean,t]
  rfl

theorem same_probe (N q : ℕ) : Minor.probe N q = matrixPower N q := by
  rw [Minor.probe,same_center]
  rfl

theorem same_column [NeZero N] (h : k ≤ N) :
    Minor.column N k = (columnOperator N k h).val := by
  rw [Minor.column,same_center]
  rfl

theorem light_scale (n : 0 < N) (q : ℕ) :
    ‖embed (Minor.probe N q)‖^2 = Cell.centered N q := by
  let : NeZero N := ⟨n.ne'⟩
  rw [same_probe,cell_weight,← light_norm]
  rfl

theorem sequence_exact (n : 0 < N) (h : k ≤ N)
    (d : w.sum ≤ k) (u : ∀ j ∈ w, 2 ≤ j) :
    Minor.reading N k w = Vacancy.sequence N k w :=
  Minor.calibrated n h d u fun j _ => light_scale n j

theorem single_exact (n : 0 < N) (h : k ≤ N) (q : ℕ) :
    Minor.reading N k [q] = extremal N k q := by
  let : NeZero N := ⟨n.ne'⟩
  rw [Minor.reading,Minor.product,Minor.scale,extremal,dite_eq_left ⟨n,h⟩]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    List.sum_cons,List.sum_nil,add_zero,same_column h,same_column (by omega : k-q ≤ N),same_probe]
  rfl

end
end Theory.Giant.Sea.FiniteRank
