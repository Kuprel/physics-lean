import FromAxioms.PalatiniVariation
import FromAxioms.FierzPauli

/-!
# The metric and connection parts of a real spin-two mode

A cosine perturbation h has derivative −k h in the sine quadrature.
The connection C is the sine amplitude, so its derivative contributes
+k C in the cosine quadrature. In the first-order action the field
variable is the perturbation of the inverse metric density.
-/
namespace FromAxioms.SpinTwoMode
noncomputable section
open Matrix Forces Curvature FirstOrderAction VariationalResponse

abbrev Vec := Fin 4 → ℝ
abbrev Tensor := Mat 4 ℝ
abbrev Connection := Conn 4 ℝ

def flat : Tensor := diagonal sgn

theorem flat_entry (i j : Fin 4) : flat i j = eta i j := by
  simp [flat, diagonal_apply, eta]

theorem sign_sq (i : Fin 4) : sgn i * sgn i = 1 := by fin_cases i <;> norm_num [sgn]

/-- First-order inverse metric increment from a covariant perturbation. -/
def inverseChange (h : Field) : Tensor := of fun i j => -(sgn i * sgn j * h i j)

theorem inverse_rule (h : Field) :
    flat * inverseChange h + (of h : Tensor) * flat = 0 := by
  ext i j
  simp only [flat, inverseChange, Matrix.add_apply, diagonal_mul, mul_diagonal, of_apply, Matrix.zero_apply]
  linear_combination -(sgn j * h i j) * sign_sq i

def density (h : Field) := PalatiniVariation.densityChange flat flat 1 (inverseChange h)

theorem density_entry (h : Field) (i j : Fin 4) :
    density h i j = -(sgn i * sgn j * h i j) + tr h / 2 * eta i j := by
  have e : pair (inverseChange h) flat = -tr h := by
    rw [pair, tr, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [flat, inverseChange, diagonal_apply, sign_sq, mul_comm]
  rw [density, PalatiniVariation.densityChange, e, one_smul, Matrix.sub_apply, Matrix.smul_apply,
    flat_entry, inverseChange, of_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- The metric connection in the sine quadrature. -/
def connection (k : Vec) (h : Field) : Connection := fun d =>
  of fun a b => sgn a * (k a * h d b - k d * h a b - k b * h a d) / 2

theorem torsion (k : Vec) {h : Field} (hh : Sym h) : TorsionFree (connection k h) := by
  intro d a b
  simp only [connection, of_apply, hh d b]
  ring

theorem compatible (k : Vec) {h : Field} (hh : Sym h) (d : Fin 4) :
    (connection k h d)ᵀ * flat + flat * connection k h d = (-k d) • (of h : Tensor) := by
  ext i j
  simp only [flat, Matrix.add_apply, mul_diagonal, diagonal_mul, transpose_apply, connection,
    of_apply, Matrix.smul_apply, smul_eq_mul, hh j i, hh i d, hh j d]
  linear_combination (k j * h d i - k d * h i j - k i * h d j) / 2 * sign_sq j +
    (k i * h d j - k d * h i j - k j * h d i) / 2 * sign_sq i

theorem trace_connection (k : Vec) {h : Field} (hh : Sym h) (d : Fin 4) :
    (connection k h d).trace = -(k d * tr h) / 2 := by
  simp only [Matrix.trace, diag_apply, connection, of_apply, tr, Finset.mul_sum,
    Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hh d i]
  ring

def linearRicci (k : Vec) (C : Connection) := ∑ a, k a • current C a

theorem entry (k : Vec) (C : Connection) (i j : Fin 4) :
    linearRicci k C i j = (∑ a, k a * C j a i) - k j * ∑ a, C a a i := by
  simp [linearRicci, current, Matrix.sum_apply, mul_sub, Finset.sum_sub_distrib, mul_ite]

theorem ricci_entry (k : Vec) {h : Field} (hh : Sym h) (i j : Fin 4) :
    2 * linearRicci k (connection k h) i j =
      ksq k * h i j - k j * contract k h i - k i * contract k h j + k i * k j * tr h := by
  have e : (∑ a, connection k h a a i) = -(k i * tr h) / 2 := by
    rw [← trace_connection k hh]
    exact Finset.sum_congr rfl fun a _ => torsion k hh a a i
  rw [entry, e, mul_sub, sub_eq_add_neg, show -(2 * (k j * (-(k i * tr h) / 2))) =
    k i * k j * tr h by ring]
  congr 1
  simp only [ksq, contract, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    connection, of_apply, hh j i]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem ricci_trace (k : Vec) {h : Field} (hh : Sym h) :
    (∑ i, sgn i * linearRicci k (connection k h) i i) = ksq k * tr h - contract2 k h := by
  have e : contract2 k h = ∑ i, sgn i * k i * contract k h i := by
    rw [contract2, Finset.sum_comm]
    simp only [contract, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have aux : 2 * (∑ i, sgn i * linearRicci k (connection k h) i i) =
      ksq k * tr h - contract2 k h - contract2 k h + ksq k * tr h := by
    rw [e]
    conv_rhs =>
      lhs; lhs; lhs; rhs; unfold tr
    conv_rhs => rhs; lhs; unfold ksq
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination sgn i * ricci_entry k hh i i
  linarith

/-- The trace adjustment comes from varying the density. -/
theorem coupling (u : Field) (R : Tensor) :
    pair (density u) R = -(1/2 : ℝ) * Reciprocity.pair u
      (fun i j => 2 * R i j - eta i j * (∑ a, sgn a * R a a)) := by
  have diag (f : Tensor) : (∑ i, ∑ j, eta i j * f i j) = ∑ i, sgn i * f i i := by
    simp [eta, ite_mul]
  have trace (f : Field) :
      (∑ i, ∑ j, sgn i * sgn j * f i j * eta i j) = tr f := by
    simp [eta, sign_sq, tr, mul_comm]
  simp only [pair, density_entry, add_mul, Reciprocity.pair, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have h₁ : (∑ i, ∑ j, tr u / 2 * eta i j * R i j) =
      tr u / 2 * (∑ i, sgn i * R i i) := by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [diag]
  have h₂ (x : ℝ) : (∑ i, ∑ j, sgn i * sgn j * u i j * (eta i j * x)) =
      tr u * x := by
    rw [← trace]
    simp only [Finset.sum_mul, mul_assoc]
  rw [h₁, h₂]
  have h₃ : (∑ i, ∑ j, sgn i * sgn j * u i j * (2 * R i j)) =
      -2 * (∑ i, ∑ j, -(sgn i * sgn j * u i j) * R i j) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h₃]
  ring

def mixed (k : Vec) (h : Field) (P : Connection) := pair (density h) (linearRicci k P)

theorem response (k : Vec) {h : Field} (hh : Sym h) (u : Field) :
    mixed k u (connection k h) =
      -(1/2 : ℝ) * Reciprocity.pair u (candidate 1 (-1) 1 (-1) 1 k h) := by
  rw [mixed, coupling, ricci_trace k hh]
  congr 2
  funext i j
  rw [ricci_entry k hh, candidate]
  ring

end
end FromAxioms.SpinTwoMode
