import math.EuclideanWordConnected

/-!
# Checks for the free energy of the string limit

The examples evaluate the divisor sums `σ(1) = 1`, `σ(2) = 3`, `σ(4) = 7` and `σ(6) = 12`, and
restate the connected expansion and the two free energies at `t = 1`. The axiom reports cover the
main steps.
-/

open Theory.EuclideanWord Theory.EuclideanWord.Strings
open Filter Topology
open scoped Nat Real

example : ArithmeticFunction.sigma 1 1 = 1 := by decide
example : ArithmeticFunction.sigma 1 2 = 3 := by decide
example : ArithmeticFunction.sigma 1 4 = 7 := by decide
example : ArithmeticFunction.sigma 1 6 = 12 := by decide

/-- The connected expansion at `b = 1`. -/
example : HasSum (fun n : ℕ+ =>
      (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) / ((n : ℕ) : ℝ) * Real.exp (-1) ^ (n : ℕ))
    (-Real.log (Theory.ThermalCircle.euler 1)) :=
  log_euler one_pos

/-- The SU(N) free energy at `t = 1`. -/
example : Tendsto (fun N => Real.log (torusZSU N 1)) atTop
    (𝓝 (2 * ∑' n : ℕ+, (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) / ((n : ℕ) : ℝ) *
      Real.exp (-(1 / 2)) ^ (n : ℕ))) :=
  torusZSU_free_energy one_pos

#print axioms Strings.coverWeight_summable
#print axioms Strings.coverWeight_fiber
#print axioms Strings.coverWeight_divisors
#print axioms Strings.log_euler
#print axioms Strings.diagrams_exp
#print axioms Strings.torusZSU_free_energy
#print axioms Strings.torusZ_free_energy
