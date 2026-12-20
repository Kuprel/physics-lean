import math.AdSGreen
import math.D3Beta

/-!
# The Klein–Gordon norm of every global AdS scalar mode

The polynomial has boundary value one. Differentiation raises both weight
parameters and lowers the radial index. Green's formula then reduces the
physical norm to a single beta integral. No norm formula enters as an input.
-/
namespace Theory.AdSNormal
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Finset

variable {b a : ℝ}

def jacobiMass (b a : ℝ) (n : ℕ) :=
  ∫ x in Ioo (0:ℝ) 1, weight b a x * (poly b a n x * poly b a n x)

private theorem lower_coeff (hb : 0 < b) (a : ℝ) (n j : ℕ) :
    coeff b a (n+1) (j+1) * ((j:ℝ)+1) =
      (-((n:ℝ)+1)*(n+a+b)/b) * coeff (b+1) (a+1) n j := by
  induction j with
  | zero =>
    simp only [coeff, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  | succ j ih =>
    conv_lhs => rw [coeff]
    conv_rhs => rw [coeff]
    push_cast
    have hj : (j:ℝ)+1 ≠ 0 := by positivity
    have hj' : (j:ℝ)+1+1 ≠ 0 := by positivity
    have hc : (j:ℝ)+1+b ≠ 0 := by positivity
    rw [show (j:ℝ)+(b+1) = j+1+b by ring]
    rw [show coeff b a (n+1) (j+1) =
      (-((n:ℝ)+1)*(n+a+b)/b) * coeff (b+1) (a+1) n j / (j+1) from
        (eq_div_iff hj).mpr ih]
    field_simp
    ring

theorem lower_poly (hb : 0 < b) (a : ℝ) (n : ℕ) (x : ℝ) :
    deriv (poly b a (n+1)) x =
      (-((n:ℝ)+1)*(n+a+b)/b) * poly (b+1) (a+1) n x := by
  rw [poly_deriv]
  dsimp only
  rw [poly, sum_range_succ', mul_sum]
  simp only [diffTerm, Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel,
    Nat.cast_add, Nat.cast_one]
  exact sum_congr rfl fun j _ => by rw [lower_coeff hb, mul_assoc]

theorem jacobiMass_succ (hb : 0 < b) (ha : 0 < a) (n : ℕ) :
    jacobiMass b a (n+1) =
      (((n:ℝ)+1)*(n+a+b)/b^2) * jacobiMass (b+1) (a+1) n := by
  let u := poly b a (n+1)
  let c := -((n:ℝ)+1)*(n+a+b)/b
  have hi := weighted_int hb ha ((poly_smooth b a (n+1)).continuous.mul
    (poly_smooth b a (n+1)).continuous)
  have hj := weighted_int (by positivity : 0 < b+1) (by positivity : 0 < a+1)
    ((poly_smooth (b+1) (a+1) n).continuous.mul (poly_smooth (b+1) (a+1) n).continuous)
  simp only [Pi.mul_apply] at hi hj
  have h : (freq b a (n+1)^2 - (a+b-1)^2) * jacobiMass b a (n+1) =
      (4*c^2) * jacobiMass (b+1) (a+1) n := by
    rw [sub_mul, sub_eq_iff_eq_add, jacobiMass, jacobiMass, ← integral_const_mul,
      ← integral_const_mul, ← integral_const_mul, ← integral_add (hj.const_mul _) (hi.const_mul _)]
    refine Eq.trans (b := ∫ x in Ioo (0:ℝ) 1, weight b a x * (u x * jacobi b a u x)) ?_ ?_
    · apply setIntegral_congr_fun measurableSet_Ioo
      intro x _
      dsimp only [u]
      rw [poly_eigen hb]
      ring
    · rw [green hb ha (poly_smooth _ _ _) (poly_smooth _ _ _)]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      have e : weight (b+1) (a+1) x = weight b a x * x * (1-x) := by
        simpa only [weight, add_sub_cancel_right] using powers_eq b a hx
      dsimp only [form, c, u]
      rw [lower_poly hb, e]
      ring
  have hd : freq b a (n+1)^2 - (a+b-1)^2 = 4*((n:ℝ)+1)*(n+a+b) := by
    unfold freq
    push_cast
    ring
  rw [hd] at h
  apply mul_left_cancel₀ (show 4*((n:ℝ)+1)*(n+a+b) ≠ 0 by positivity)
  rw [h]
  dsimp only [c]
  field_simp

/-- The degeneracy factor for the reciprocal energy-weighted radial norm. -/
def radialFactor (p t n : ℕ) : ℕ :=
  (n+p).choose p * (n+p+t).choose p

theorem radialFactor_pos (p t n : ℕ) : 0 < radialFactor p t n :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

theorem radialFactor_step (p t n : ℕ) :
    radialFactor (p+1) (t+1) n * (p+1)^2 =
      radialFactor p t (n+1) * ((n+1)*(n+1+p+t+1)) := by
  have h := Nat.choose_succ_right_eq (n+1+p) p
  rw [Nat.add_sub_cancel] at h
  have e := (Nat.add_one_mul_choose_eq (n+1+p+t) p).symm
  rw [radialFactor, radialFactor, show n+(p+1) = n+1+p by omega,
    show n+1+p+(t+1) = n+1+p+t+1 by omega, sq, mul_mul_mul_comm, h, e]
  ring

theorem jacobiMass_zero (p t : ℕ) :
    ((t:ℝ)+p+1) * ((p+t).choose p:ℝ) * jacobiMass (p+1) (t+1) 0 = 1 := by
  have h := Giant.beta_choose (show p ≤ p+t by omega)
  rw [Nat.add_sub_cancel_left] at h
  have hj : ((p+t).choose p:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show p ≤ p+t by omega)).ne'
  apply Complex.ofReal_injective
  simp only [jacobiMass, poly, Nat.zero_add, sum_range_one, coeff, pow_zero, mul_one,
    weight, add_sub_cancel_right, powers, Real.rpow_natCast]
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.ofReal_natCast,
    ← integral_complex_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one]
  rw [add_comm (t:ℂ), ← Nat.cast_add, mul_right_comm, h, inv_mul_cancel₀ hj]

/-- A normalized Jacobi polynomial has a reciprocal binomial norm even
at the coincident indicial roots p = 0. -/
theorem jacobiMass_formula (p t n : ℕ) :
    (2*(n:ℝ) + (t+p+1)) * (radialFactor p t n:ℝ) * jacobiMass (p+1) (t+1) n = 1 := by
  induction n generalizing p t with
  | zero =>
    simpa [radialFactor] using jacobiMass_zero p t
  | succ n ih =>
    have h : (radialFactor (p+1) (t+1) n:ℝ) * ((p:ℝ)+1)^2 =
        (radialFactor p t (n+1):ℝ) * (((n:ℝ)+1)*(n+1+p+t+1)) := by
      exact_mod_cast radialFactor_step p t n
    have e := ih (p+1) (t+1)
    rw [jacobiMass_succ (by positivity) (by positivity)]
    refine Eq.trans ?_ e
    push_cast
    rw [show (n:ℝ)+(t+1)+(p+1) = n+1+p+t+1 by ring]
    have d : ((p:ℝ)+1)^2 ≠ 0 := by positivity
    rw [show (radialFactor (p+1) (t+1) n:ℝ) =
      (radialFactor p t (n+1):ℝ) * (((n:ℝ)+1)*(n+1+p+t+1)) / ((p:ℝ)+1)^2 from
        (eq_div_iff d).mpr h]
    ring

end
end Theory.AdSNormal
