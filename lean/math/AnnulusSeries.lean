import Mathlib
import math.Irreducible

/-!
# Spectral sums for the annulus

Control the derivative by the series at half the argument. This also
controls width times the derivative as the width tends to infinity.
Signed boundary overlaps are allowed. No gap above the vacuum is needed.
-/
namespace Theory.Annulus
open Filter Set Topology Real
noncomputable section
variable {ι : Type*}

structure Series (ι : Type*) where
  energy : ι → ℝ
  weight : ι → ℝ
  nonneg : ∀ i, 0 ≤ energy i
  finite : ∀ t : ℝ, 0 < t → Summable fun i => weight i * exp (-(t*energy i))

namespace Series
variable (S : Series ι)

def term (t : ℝ) (i : ι) := S.weight i * exp (-(t*S.energy i))
def rate (t : ℝ) (i : ι) := -S.energy i * S.term t i
def Z (t : ℝ) := ∑' i, S.term t i
def D (t : ℝ) := ∑' i, S.rate t i

theorem norm_term (t : ℝ) (i : ι) :
    ‖S.term t i‖ = |S.weight i| * exp (-(t*S.energy i)) := by
  rw [term,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]

theorem mono {r t : ℝ} (h : r ≤ t) (i : ι) : ‖S.term t i‖ ≤ ‖S.term r i‖ := by
  rw [S.norm_term,S.norm_term]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right h (S.nonneg i)))) (abs_nonneg _)

theorem half {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    ‖t*S.rate t i‖ ≤ 2*‖S.term (t/2) i‖ := by
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg ht,rate,norm_mul,norm_neg,Real.norm_eq_abs,
    abs_of_nonneg (S.nonneg i),S.norm_term,S.norm_term]
  have h : t*S.energy i/2 ≤ exp (t*S.energy i/2) := by
    linarith only [add_one_le_exp (t*S.energy i/2)]
  calc
    _ = 2*|S.weight i| *(t*S.energy i/2)*exp (-(t*S.energy i)) := by ring
    _ ≤ 2*|S.weight i| *exp (t*S.energy i/2)*exp (-(t*S.energy i)) := by gcongr
    _ = _ := by rw [mul_assoc,← exp_add,show t*S.energy i/2 + -(t*S.energy i) =
      -(t/2*S.energy i) by ring,mul_assoc]

theorem major {r t : ℝ} (hr : 0 < r) (ht : r ≤ t) (i : ι) :
    ‖S.rate t i‖ ≤ (2/r)*‖S.term (r/2) i‖ := by
  have h := S.half (hr.le.trans ht) i
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (hr.trans_le ht)] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ hr,mul_comm]
  exact (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans
    (h.trans (mul_le_mul_of_nonneg_left (S.mono (by linarith) i) (by norm_num)))

theorem summable_rate {t : ℝ} (ht : 0 < t) : Summable (S.rate t) :=
  Summable.of_norm_bounded (((S.finite (t/2) (by positivity)).norm).mul_left (2/t))
    (S.major ht le_rfl)

theorem diff {t : ℝ} (ht : 0 < t) : HasDerivAt S.Z (S.D t) t := by
  have hr : 0 < t/2 := by positivity
  have h : t ∈ Ioi (t/2) := by exact half_lt_self ht
  refine hasDerivAt_tsum_of_isPreconnected
    (g:=fun i x => S.term x i) (g':=fun i x => S.rate x i)
    ((S.finite (t/2/2) (by positivity)).norm.mul_left (2/(t/2))) isOpen_Ioi isPreconnected_Ioi
    ?_ (fun i x hx => S.major hr (le_of_lt hx) i) h (S.finite t ht) h
  intro i x _
  have e := (((hasDerivAt_id' x).mul_const (S.energy i)).neg.exp).const_mul (S.weight i)
  convert! e using 1
  simp only [rate,term,Pi.neg_apply]
  ring

theorem decay (hp : ∀ i, 0 < S.energy i) : Tendsto S.Z atTop (𝓝 0) := by
  have h (i) : Tendsto (fun t => S.term t i) atTop (𝓝 0) := by
    simpa [term,Function.comp_def] using!
      (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (hp i))).const_mul
        (S.weight i)
  have e := tendsto_tsum_of_dominated_convergence (S.finite 1 one_pos).norm h
    (by filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht; exact S.mono ht)
  simpa [Z] using! e

theorem decay_rate (hp : ∀ i, 0 < S.energy i) :
    Tendsto (fun t => t*S.D t) atTop (𝓝 0) := by
  have h (i) : Tendsto (fun t => t*S.rate t i) atTop (𝓝 0) := by
    have e := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.atTop_mul_const (hp i))).const_mul (-S.weight i)
    rw [mul_zero] at e
    refine e.congr fun t => ?_
    simp only [Function.comp_apply,id_eq,pow_one,rate,term]
    ring
  have e := tendsto_tsum_of_dominated_convergence ((S.finite 1 one_pos).norm.mul_left 2) h (by
    filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht i
    exact (S.half (by linarith : 0 ≤ t) i).trans
      (mul_le_mul_of_nonneg_left (S.mono (by linarith : 1 ≤ t/2) i) (by norm_num)))
  simpa only [tsum_zero,tsum_mul_left,D] using! e
end Series
end
end Theory.Annulus
