import FromAxioms.FermiWindow

/-!
# The second moment of the thermal window

On the positive half-line K(x) = B(x) − 4 B(2x) with
B(x) = ∑ n exp(−nx). Absolute summability after weighting by x²
justifies integration of the series. The last sum is ζ(2).
-/
namespace FromAxioms.FermiGas
noncomputable section
open MeasureTheory Real Filter Topology Set
open scoped ContDiff

def boseTerm (a : ℝ) (n : ℕ) (x : ℝ) := n * (x^2 * exp (-(n*a)*x))
def bose (a x : ℝ) := x^2 * (exp (-(a*x)) / (1 - exp (-(a*x)))^2)

theorem term_int {a : ℝ} (ha : 0 < a) (n : ℕ) : IntegrableOn (boseTerm a n) (Ioi 0) := by
  unfold boseTerm
  by_cases hn : n = 0
  · simp [hn]
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := ((2:ℕ):ℝ)) (by norm_num)
    (p := 1) zero_lt_one (b := n*a) (by positivity)
  simpa [IntegrableOn] using! h.const_mul (n:ℝ)

theorem gamma_two {b : ℝ} (hb : 0 < b) :
    (∫ x in Ioi (0:ℝ), x^2 * exp (-b*x)) = 2 / b^3 := by
  have he := integral_rpow_mul_exp_neg_mul_rpow (q := ((2:ℕ):ℝ)) (p := 1)
    zero_lt_one (by norm_num) hb
  simp only [div_one,Real.rpow_neg hb.le,Gamma_nat_eq_factorial] at he
  rw [show ((2:ℕ):ℝ)+1 = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at he
  simpa [Nat.factorial,div_eq_mul_inv,mul_comm] using! he

theorem term_eval {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∫ x in Ioi (0:ℝ), boseTerm a n x) = (2/a^3) * (1/(n:ℝ)^2) := by
  by_cases hn : n = 0
  · simp [boseTerm,hn]
  unfold boseTerm
  rw [integral_const_mul,gamma_two (by positivity : 0 < n*a)]
  field_simp

theorem series {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasSum (fun n => boseTerm a n x) (bose a x) := by
  have he : ‖exp (-(a*x))‖ < 1 := by
    rw [Real.norm_of_nonneg (exp_pos _).le,Real.exp_lt_one_iff]
    exact neg_neg_of_pos (mul_pos ha hx)
  apply ((hasSum_coe_mul_geometric_of_norm_lt_one he).mul_left (x^2)).congr_fun
  intro n
  rw [boseTerm,← Real.exp_nat_mul,show (n:ℝ) * -(a*x) = -(n*a)*x by ring]
  ring

theorem bose_integral {a : ℝ} (ha : 0 < a) :
    (∫ x in Ioi (0:ℝ), bose a x) = 2/a^3 * (π^2/6) := by
  have he : HasSum (fun n => ∫ x in Ioi (0:ℝ), boseTerm a n x) (2/a^3 * (π^2/6)) :=
    (hasSum_zeta_two.mul_left (2/a^3)).congr_fun (term_eval ha)
  have hp (n x) : ‖boseTerm a n x‖ = boseTerm a n x :=
    Real.norm_of_nonneg (by unfold boseTerm; positivity)
  have hs := hasSum_integral_of_summable_integral_norm (F := boseTerm a)
    (μ := volume.restrict (Ioi 0)) (term_int ha) (by simp_rw [hp]; exact he.summable)
  rw [← hs.unique he]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (series ha hx).tsum_eq.symm


theorem bose_int {a : ℝ} (ha : 0 < a) : IntegrableOn (bose a) (Ioi 0) := by
  by_contra hn
  have he := bose_integral ha
  rw [integral_undef hn] at he
  exact (ne_of_gt (by positivity : 0 < 2/a^3 * (π^2/6))) he.symm

theorem bose_difference {x : ℝ} (hx : 0 < x) : x^2*K x = bose 1 x - 4*bose 2 x := by
  rw [← K_even,K,bose,bose,one_mul,← mul_neg,two_mul,Real.exp_add,← sq]
  have hp := exp_pos (-x)
  have he : exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1 : 0 < 1 - exp (-x) := by linarith
  have h2 : 0 < 1 - exp (-x)^2 := by nlinarith
  field_simp
  ring

theorem variance : (∫ x, x^2 * K x) = π^2/3 := by
  have hv : (∫ x in Ioi (0:ℝ), x^2 * K x) =
      ∫ x in Ioi (0:ℝ), bose 1 x - 4*bose 2 x :=
    integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx => bose_difference hx)
  have he (x : ℝ) : |x|^2 * K |x| = x^2 * K x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,K_even,neg_sq]
  have hs := integral_comp_abs (f := fun x => x^2 * K x)
  simp_rw [he] at hs
  rw [hs,hv,integral_sub (bose_int zero_lt_one) ((bose_int two_pos).const_mul 4),
    integral_const_mul,bose_integral zero_lt_one,bose_integral two_pos]
  ring


end
end FromAxioms.FermiGas
