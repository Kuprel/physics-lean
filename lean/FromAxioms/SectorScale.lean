import FromAxioms.FaceTaylor

/-!
# Overall scale in four Euclidean dimensions

For N internal lines and L loops the common Schwinger scale t occurs
to power N−1−2L. If N ≤ 2L subtract Taylor degree d = 2L−N in the
quadratic external-momentum form q. The integral Taylor remainder
supplies exactly t^(d+1). Integrate t first, retaining the interpolation
parameter u on a compact interval. A is the positive mass term.
-/
namespace FromAxioms.SectorScale
open MeasureTheory Real FaceTaylor
noncomputable section

def numerator (d : ℕ) (q u : ℝ) :=
  (1-u)^d / (d.factorial:ℝ) * (-q)^(d+1)

def scale (N L : ℕ) (A q u : ℝ) :=
  if 2*L < N then (1/(A+q))^(N-2*L) * ((N-2*L-1).factorial:ℝ)
  else numerator (2*L-N) q u / (A+u*q)

theorem convergent (N L : ℕ) {A q : ℝ} (ha : 0 < A) (hq : 0 ≤ q)
    (u : ℝ) (h : 2*L < N) :
    (∫ t : ℝ in Set.Ioi 0, t^(N-2*L-1) * exp (-((A+q)*t))) = scale N L A q u := by
  let k := N-2*L-1
  have h₀ : N-2*L = k+1 := by unfold k; omega
  have e := integral_rpow_mul_exp_neg_mul_Ioi
    (by positivity : 0 < (k:ℝ)+1) (add_pos_of_pos_of_nonneg ha hq)
  simp only [add_sub_cancel_right,Gamma_nat_eq_factorial,Real.rpow_natCast] at e
  rw [← Nat.cast_succ, Real.rpow_natCast] at e
  rw [scale,if_pos h]
  change _ = (1/(A+q))^(N-2*L) * (k.factorial:ℝ)
  convert e using 2
  rw [h₀]

theorem cancellation (A q : ℝ) (d : ℕ) {t : ℝ} (ht : 0 < t) :
    exp (-(A*t)) / t^(d+1) * (exp (-q*t) -
      taylorWithinEval (fun u => exp ((-q*t)*u)) d (Set.uIcc 0 1) 0 1) =
    ∫ u : ℝ in 0..1, numerator d q u * exp (-((A+u*q)*t)) := by
  have e := taylor_integral_remainder (n := d) (x₀ := (0:ℝ)) (x := 1)
    (f := fun u => exp ((-q*t)*u)) (by fun_prop)
  simp only [mul_one] at e
  rw [e,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  dsimp only
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc zero_ne_one)
      (by fun_prop) hu,iteratedDeriv_exp_const_mul,smul_eq_mul,numerator]
  rw [show -((A+u*q)*t) = -(A*t) + (-q*t)*u by ring,Real.exp_add,mul_pow (-q)]
  field_simp

theorem subtracted (N L : ℕ) {A q u : ℝ} (ha : 0 < A) (hq : 0 ≤ q)
    (hu : 0 ≤ u) (h : N ≤ 2*L) :
    (∫ t : ℝ in Set.Ioi 0, numerator (2*L-N) q u * exp (-((A+u*q)*t))) =
      scale N L A q u := by
  have he := integral_exp_mul_Ioi (neg_lt_zero.mpr (add_pos_of_pos_of_nonneg ha
    (mul_nonneg hu hq))) 0
  rw [integral_const_mul,scale,if_neg (not_lt_of_ge h)]
  simp only [neg_mul,mul_zero,exp_zero] at he
  rw [he,neg_div_neg_eq]
  ring

variable {ι : Type} {a q u : Fn ι}

theorem regular (N L : ℕ) (ha : Regular a) (hq : Regular q) (hu : Regular u)
    (pa : ∀ x ∈ cube _, 0 < a x) (pq : ∀ x ∈ cube _, 0 ≤ q x) (pu : ∀ x ∈ cube _, 0 ≤ u x) :
    Regular (fun x => scale N L (a x) (q x) (u x)) := by
  unfold scale
  split
  · exact (((Regular.const 1).div (ha.add hq) (fun x hx =>
      (add_pos_of_pos_of_nonneg (pa x hx) (pq x hx)).ne')).pow _).mul (Regular.const _)
  · have hn : Regular (fun x => -q x) := by simpa using (Regular.const (-1)).mul hq
    refine Regular.div ?_ (ha.add (hu.mul hq)) (fun x hx =>
      (add_pos_of_pos_of_nonneg (pa x hx) (mul_nonneg (pu x hx) (pq x hx))).ne')
    exact ((((Regular.const 1).sub hu).pow _).div (Regular.const _)
      (fun _ _ => by positivity)).mul (hn.pow _)

end
end FromAxioms.SectorScale
