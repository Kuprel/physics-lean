import math.EuclideanWordStrings

/-!
# Checks for the string limit of U(N) gauge theory on a torus

The examples evaluate the Casimir on the fundamental, determinant and adjoint representations of
U(3), check that the U(1) case is the flux sum of row 7i with its instanton form, and restate the
large-`N` limit at `t = 1`. The axiom reports cover the main steps.
-/

open Theory.EuclideanWord Theory.EuclideanWord.Strings
open Filter Topology
open scoped Nat Real

/-- The fundamental representation of U(3) has Casimir `N = 3`. -/
example : casimir 3 ![1, 0, 0] = 3 := by
  simp [casimir, Fin.sum_univ_succ]

/-- The determinant representation of U(3) has Casimir `N = 3`: one unit of U(1) charge in each
row. -/
example : casimir 3 ![1, 1, 1] = 3 := by
  simp [casimir, Fin.sum_univ_succ]

/-- The adjoint representation of U(3) has Casimir `2N = 6`. -/
example : casimir 3 ![1, 0, -1] = 6 := by
  simp [casimir, Fin.sum_univ_succ]

/-- The doubled fermion momenta of the adjoint of U(3) are `4, 0, -4`, against `2, 0, -2` in the
ground state: the kinetic energy `(16 - 4) + 0 + (16 - 4) = 24` is four times the Casimir. -/
example : 4 * casimir 3 ![1, 0, -1] = (4 ^ 2 - 2 ^ 2) + (0 ^ 2 - 0 ^ 2) + ((-4) ^ 2 - (-2) ^ 2) := by
  simp [casimir, Fin.sum_univ_succ]

/-- For U(1) Migdal's sum is the flux sum of row 7i. -/
example (t : ℝ) : torusZ 1 t = ∑' m : ℤ, Real.exp (-(t * ((m : ℝ) ^ 2 / 2))) :=
  torusZ_one t

/-- The U(1) flux–instanton duality on a torus of area parameter `t = 1`. -/
example : torusZ 1 1 = Real.sqrt (2 * π) * ∑' n : ℤ, Real.exp (-(2 * π ^ 2 * (n : ℝ) ^ 2)) := by
  have h := torusZ_one_instanton (t := 1) one_pos
  simp only [div_one] at h
  exact h

/-- Migdal's sum for U(3) converges. -/
example : Summable fun w : Weight 3 => Real.exp (-(1 / (2 * 3) * (casimir 3 w.1 : ℝ))) := by
  have h := torusZ_summable (N := 3) (by norm_num) one_pos
  push_cast at h
  exact h

/-- Gross–Taylor at `t = 1`: free strings of tension `λ/2` in two orientations. -/
example : Tendsto (fun N => torusZ N 1) atTop
    (𝓝 ((∑' m : ℤ, Winding.fluxWeight 1 m) *
      (∑' n : ℕ, (Nat.card {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) // Commute p.1 p.2} :
        ℝ) / n ! * Real.exp (-(1 / 2)) ^ n) ^ 2)) :=
  gross_taylor one_pos

#print axioms Strings.casimir_fermions
#print axioms Strings.torusZ_one
#print axioms Strings.torusZ_one_instanton
#print axioms Strings.casimir_assemble_norm
#print axioms Strings.casimir_lower
#print axioms Strings.torusZ_eq
#print axioms Strings.diagram_summable
#print axioms Strings.summand_le
#print axioms Strings.summand_tendsto
#print axioms Strings.torusZ_summable
#print axioms Strings.diagram_tsum
#print axioms Strings.card_conjClasses
#print axioms Strings.commuting_pairs
#print axioms Strings.torusZ_tendsto
#print axioms Strings.gross_taylor
