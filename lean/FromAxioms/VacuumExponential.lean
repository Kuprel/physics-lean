import FromAxioms.FieldPowers

/-!
# Entire vectors and the vacuum characteristic function

We exponentiate on the vacuum by an absolutely norm-convergent vector
series for every complex parameter. This avoids any boundedness
assumption on the polynomial field operator.
-/
namespace FromAxioms.FreeField
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Filter Topology
open QuantumField CompletedFock
open scoped NNReal

variable {M : Type*} [Fintype M] (a : M → ℂ)

def expTerm (z : ℂ) (n : ℕ) := (z^n / (n.factorial : ℂ)) • embed (iterateVac a n)

theorem norm_term (z : ℂ) (n : ℕ) :
    ‖expTerm a z n‖ = ‖z‖^n / n.factorial * ‖embed (iterateVac a n)‖ := by
  simp [expTerm,norm_smul]

theorem term_step (z : ℂ) (n : ℕ) :
    ((n:ℝ)+1)^2 * ‖expTerm a z (n+1)‖^2 =
      (2*(n:ℝ)+1) * (‖z‖^2 * var a) * ‖expTerm a z n‖^2 := by
  rw [norm_term,norm_term,mul_pow,norm_step,Nat.factorial_succ,pow_succ ‖z‖]
  push_cast
  field_simp

theorem exp_summable (z : ℂ) : Summable (expTerm a z) := by
  refine summable_of_ratio_norm_eventually_le (by norm_num : (1:ℝ)/2 < 1) ?_
  have he := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (8 * (‖z‖^2 * var a)))
  filter_upwards [he] with n hn
  have hh : (2*(n:ℝ)+1) * (‖z‖^2 * var a) ≤ ((n:ℝ)+1)^2 * (1/2)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2*(n:ℝ)+1)]
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((n:ℝ)+1)^2)
  rw [term_step,mul_pow (1/2:ℝ),← mul_assoc (((n:ℝ)+1)^2)]
  exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

def expVac (z : ℂ) : Hilbert M := ∑' n, expTerm a z n

def seriesTerm (z : ℂ) (n : ℕ) := z^n / (n.factorial : ℂ) * scalarMoment a n

theorem vacuum_series (z : ℂ) :
    HasSum (seriesTerm a z) ⟪embed (1 : Fock M),expVac a z⟫_ℂ := by
  have hs := (innerSL ℂ (embed (1 : Fock M))).hasSum (exp_summable a z).hasSum
  change HasSum (fun n => ⟪embed (1 : Fock M),expTerm a z n⟫_ℂ) _ at hs
  simp only [expTerm,inner_smul_right] at hs
  exact hs


theorem even_step (z : ℂ) (n : ℕ) :
    seriesTerm a z (2*(n+1)) =
      seriesTerm a z (2*n) * (cov a a * z^2/2) / (n+1:ℂ) := by
  rw [seriesTerm,seriesTerm,Nat.mul_succ,scalar_step,Nat.factorial_succ,Nat.factorial_succ,
    pow_add]
  push_cast
  have h1 : (2:ℂ) * n + 1 ≠ 0 := by exact_mod_cast (by omega : 2*n+1 ≠ 0)
  have h2 : (2:ℂ) * n + 1 + 1 ≠ 0 := by exact_mod_cast (by omega : 2*n+1+1 ≠ 0)
  have h3 : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : n+1 ≠ 0)
  field_simp
  ring

theorem even_term (z : ℂ) (n : ℕ) :
    seriesTerm a z (2*n) = (cov a a * z^2/2)^n / n.factorial := by
  induction n with
  | zero => simp [seriesTerm,zeroth]
  | succ n ih =>
    rw [even_step,ih,pow_succ (cov a a * z^2/2) n,Nat.factorial_succ]
    push_cast
    rw [div_mul_eq_div_div,div_right_comm,div_mul_eq_mul_div]

theorem power_exp (z : ℂ) : HasSum (fun n : ℕ => z^n / (n.factorial:ℂ)) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  refine (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) z).congr_fun fun n => ?_
  rw [NormedSpace.expSeries_apply_eq,smul_eq_mul,div_eq_inv_mul]

theorem exp_value (z : ℂ) :
    ⟪embed (1 : Fock M),expVac a z⟫_ℂ = Complex.exp (cov a a * z^2/2) := by
  apply (vacuum_series a z).unique
  suffices h : HasSum (fun n => seriesTerm a z (2*n)) (Complex.exp (cov a a * z^2/2)) by
    have ho : HasSum (fun n => seriesTerm a z (2*n+1)) 0 := by
      simp [seriesTerm,odd_moment]
    simpa using HasSum.even_add_odd (f := seriesTerm a z) h ho
  simp_rw [even_term]
  exact power_exp _


open MeasureTheory ProbabilityTheory

/-- The observable law is specified by its vacuum characteristic function.
The operator exponential on the vacuum is the convergent series above. -/
def HasVacuumLaw (P : Measure ℝ) : Prop :=
  ∀ t : ℝ, charFun P t = ⟪embed (1 : Fock M),expVac a (t * Complex.I)⟫_ℂ

theorem gaussian_law (P : Measure ℝ) [IsProbabilityMeasure P] :
    HasVacuumLaw a P ↔ P = gaussianReal 0 (var a) := by
  have he : HasVacuumLaw a (gaussianReal 0 (var a)) := by
    intro t
    rw [charFun_gaussianReal,exp_value,var_eq,mul_pow,Complex.I_sq]
    push_cast
    congr 1
    ring
  constructor
  · intro hp
    exact Measure.ext_of_charFun (funext fun t => (hp t).trans (he t).symm)
  · rintro rfl
    exact he


end
end FromAxioms.FreeField
