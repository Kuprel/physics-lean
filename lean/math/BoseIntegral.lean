import Mathlib
import math.Irreducible

/-! # Bose integrals, including the lower critical dimension

The geometric expansion is integrated term by term. Conversely, if the
positive Bose integrand is integrable, dominated convergence forces the
corresponding p-series to be summable.
-/
namespace Theory.BoseIntegral
open MeasureTheory Real Set Filter
noncomputable section

def weight (s a x : ℝ) := x ^ (s-1) / (exp (a*x) - 1)
def term (s a : ℝ) (n : ℕ) (x : ℝ) := x ^ (s-1) * exp (-((↑(n+1) : ℝ)*a)*x)
def zeta (s : ℝ) := ∑' n : ℕ, 1 / (↑(n+1) : ℝ) ^ s
variable {s a : ℝ}

theorem series (s : ℝ) (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n => term s a n x) (weight s a x) := by
  have hp := mul_pos ha hx
  have h := (hasSum_geometric_of_lt_one (exp_pos (-(a*x))).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos hp))).mul_left (x ^ (s-1) * exp (-(a*x)))
  convert! h using 1
  · funext n
    rw [term, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  · have he := Real.one_lt_exp_iff.mpr hp
    rw [weight, exp_neg]
    field_simp

theorem term_int (hs : 0 < s) (ha : 0 < a) (n : ℕ) :
    IntegrableOn (term s a n) (Ioi 0) := by
  unfold term
  simpa only [rpow_one] using! integrableOn_rpow_mul_exp_neg_mul_rpow
    (show -1 < s-1 by linarith) (show (0:ℝ) < 1 by norm_num)
    (show 0 < (↑(n+1) : ℝ)*a by positivity)

theorem eval_term (hs : 0 < s) (ha : 0 < a) (n : ℕ) :
    (∫ x in Ioi (0:ℝ), term s a n x) = Gamma s / a ^ s * (1 / (↑(n+1) : ℝ) ^ s) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (show (0:ℝ) < 1 by norm_num)
    (show -1 < s-1 by linarith) (show 0 < (↑(n+1) : ℝ)*a by positivity)
  simp only [rpow_one, sub_add_cancel, div_one, mul_one] at h
  rw [show (∫ x in Ioi (0:ℝ), term s a n x) = _ from h,
    rpow_neg (by positivity), Real.mul_rpow (by positivity) ha.le]
  ring

theorem eval_norm (s a : ℝ) (n : ℕ) :
    (∫ x in Ioi (0:ℝ), ‖term s a n x‖) = ∫ x in Ioi (0:ℝ), term s a n x := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change ‖term s a n x‖ = term s a n x
  rw [Real.norm_of_nonneg (show 0 ≤ term s a n x from
    mul_nonneg (rpow_nonneg (le_of_lt hx) _) (exp_pos _).le)]

theorem integral (hs : 1 < s) (ha : 0 < a) :
    (∫ x in Ioi (0:ℝ), weight s a x) = Gamma s / a ^ s * zeta s := by
  have hp : 0 < s := by linarith
  have h : Summable (fun n : ℕ => 1 / (↑(n+1) : ℝ) ^ s) :=
    (summable_nat_add_iff 1).mpr (summable_one_div_nat_rpow.mpr hs)
  have ht : Summable fun n => ∫ x in Ioi (0:ℝ), ‖term s a n x‖ := by
    simp only [eval_norm, eval_term hp ha]
    exact h.mul_left _
  calc
    _ = ∫ x in Ioi (0:ℝ), ∑' n, term s a n x :=
      setIntegral_congr_fun measurableSet_Ioi fun _ hx => (series s ha hx).tsum_eq.symm
    _ = ∑' n, ∫ x in Ioi (0:ℝ), term s a n x :=
      (integral_tsum_of_summable_integral_norm (term_int hp ha) ht).symm
    _ = _ := by simp only [eval_term hp ha, tsum_mul_left, zeta]

theorem integrable_iff (hs : 0 < s) (ha : 0 < a) :
    IntegrableOn (weight s a) (Ioi 0) ↔ 1 < s := by
  have hc : 0 < Gamma s / a ^ s := div_pos (Gamma_pos_of_pos hs) (rpow_pos_of_pos ha _)
  constructor
  · intro hi
    have he : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)),
        HasSum (fun n => term s a n x) (weight s a x) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun _ hx => series s ha hx
    have hz := hasSum_integral_of_dominated_convergence (term s a)
      (fun n => (term_int hs ha n).aestronglyMeasurable)
      (fun n => (ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
        (Real.norm_of_nonneg (show 0 ≤ term s a n x from
          mul_nonneg (rpow_nonneg (le_of_lt hx) _) (exp_pos _).le)).le)
      (he.mono fun _ h => h.summable)
      (hi.congr (he.mono fun _ h => h.tsum_eq.symm)) he
    have h := hz.summable
    simp only [eval_term hs ha] at h
    exact summable_one_div_nat_rpow.mp ((summable_nat_add_iff 1).mp
      ((summable_mul_left_iff hc.ne').mp h))
  · intro h
    have hz : 0 < zeta s := by
      have ht : Summable (fun n : ℕ => 1 / (↑(n+1) : ℝ) ^ s) :=
        (summable_nat_add_iff 1).mpr (summable_one_div_nat_rpow.mpr h)
      exact ht.tsum_pos (fun n => by positivity) 0 (by positivity)
    by_contra hn
    have ht := integral h ha
    rw [integral_undef hn] at ht
    exact (mul_pos hc hz).ne ht
end
end Theory.BoseIntegral
