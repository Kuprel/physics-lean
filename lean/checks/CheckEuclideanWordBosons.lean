import math.EuclideanWordBosons

/-!
# Checks for the bosonic and modular forms of the U(N) torus limit

The examples count boxes, restate Euler's product at `x = 1/2`, check that the Casimir factor of
the modular form is one at the self-dual area `t = 4π`, and restate the limit, its modular form and
its Cardy growth. The axiom reports cover the main steps.
-/

open Theory.EuclideanWord Theory.EuclideanWord.Strings
open Filter Topology
open scoped Nat Real

/-- Two columns of height two make a diagram with four boxes. -/
example : Strings.size (Finsupp.single 1 2) = 4 := by
  rw [size_single]

/-- Euler's product at `x = 1/2`. -/
example : HasProd (fun k : ℕ => (1 - (1 / 2 : ℝ) ^ (k + 1))⁻¹)
    (∑' δ : Diagram, (1 / 2 : ℝ) ^ Strings.size δ) :=
  euler_diagrams (by norm_num) (by norm_num)

/-- At `x = e^{-1}` the diagram sum is the inverse of the Dedekind product of `ThermalEta`. -/
example : ∑' δ : Diagram, Real.exp (-1) ^ Strings.size δ = (Theory.ThermalCircle.euler 1)⁻¹ :=
  diagrams_euler one_pos

/-- At the self-dual area `t = 4π`, where `t/2 = 8π²/t`, the Casimir factor of the modular form
is one. -/
example : Real.exp (2 * π ^ 2 / (3 * (4 * π)) - 4 * π / 24) = 1 := by
  have h : 2 * π ^ 2 / (3 * (4 * π)) = 4 * π / 24 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    ring
  rw [h, sub_self, Real.exp_zero]

/-- The U(N) limit at `t = 1` is the flux sum over two free chiral bosons. -/
example : Tendsto (fun N => torusZ N 1) atTop
    (𝓝 ((∑' m : ℤ, Winding.fluxWeight 1 m) / Theory.ThermalCircle.euler (1 / 2) ^ 2)) :=
  torusZ_tendsto_bosons one_pos

/-- The U(N) limit is the U(1) flux sum times the inverse square of the Dedekind product. -/
example (t : ℝ) :
    stringZ t =
      (∑' m : ℤ, Winding.fluxWeight t m) * (Theory.ThermalCircle.euler (t / 2))⁻¹ ^ 2 := by
  rw [stringZ, inv_pow, div_eq_mul_inv]

/-- The modular form at `t = 1`. -/
example : stringZ 1 = Real.sqrt (1 / (8 * π)) * Real.exp (2 * π ^ 2 / (3 * 1) - 1 / 24) *
    (∑' n : ℤ, Real.exp (-(2 * π ^ 2 * (n : ℝ) ^ 2 / 1))) /
      Theory.ThermalCircle.euler (8 * π ^ 2 / 1) ^ 2 :=
  stringZ_modular one_pos

/-- Cardy growth: central charge two. -/
example : Tendsto (fun t => stringZ t / (Real.sqrt (t / (8 * π)) * Real.exp (2 * π ^ 2 / (3 * t))))
    (𝓝[>] 0) (𝓝 1) :=
  stringZ_small_area

#print axioms Strings.trunc_hasSum
#print axioms Strings.euler_diagrams
#print axioms Strings.diagrams_euler
#print axioms Strings.euler_pos
#print axioms Strings.torusZ_tendsto_bosons
#print axioms Strings.stringZ_dedekind
#print axioms Strings.stringZ_modular
#print axioms Strings.flux_tendsto_one
#print axioms Strings.diagrams_tendsto_one
#print axioms Strings.stringZ_small_area
