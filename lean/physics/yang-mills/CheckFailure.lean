import CheckFlagPeak

/-!
# Exceptional-field probability under the physical Wilson law

Keep the signed spectators in the numerator and the actual Wilson
partition in the denominator. No bound independent of volume is
assumed for their ratio.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open WilsonCovers
namespace Blocking
open YM YM.Lattice YM.Wilson YM.RG YM.Source YM.Labels
open scoped Classical

variable {G : Gauge} {c : Side} {X : Support c} {U V : Config G c}

variable {d : ℕ} {F : Frame G d} {o : Site c} {P : Coefficient F c}
  {A : Hol G} {R : Rep G c} {κ B : ℝ} {n : ℕ}
open Real

open WilsonPacking
variable {w : ℝ} {H : Activities G c} {p : BudgetPoint}

variable {δ : ℝ} {k : ℕ} {Y T : Support c}
variable {σ C Λ ε : ℝ}

def representedProbability (R : Rep G c) (E : Set (Config G c)) :=
  (∫ U in E, R.eval U ∂YM.Wilson.prior G c) /
    (∫ U, R.eval U ∂YM.Wilson.prior G c)

def peakIntegral (o : Site c) (R : Rep G c) (δ : ℝ) :=
  ∫ U, exp (R.exponent U) * peak o R δ U ∂YM.Wilson.prior G c

def peakRatio (o : Site c) (R : Rep G c) (δ : ℝ) :=
  peakIntegral o R δ / (∫ U, R.eval U ∂YM.Wilson.prior G c)

theorem peakIntegral_nonneg (o : Site c) (R : Rep G c) (δ : ℝ) :
    0 ≤ peakIntegral o R δ :=
  integral_nonneg fun _ => mul_nonneg (exp_pos _).le (peak_nonneg ..)

theorem peakRatio_nonneg (h : ∀ U, 0 < R.eval U) (o : Site c) (δ : ℝ) :
    0 ≤ peakRatio o R δ :=
  div_nonneg (peakIntegral_nonneg ..) (integral_nonneg fun x => (h x).le)

theorem failure_estimate (r : R.Lawful σ C Λ ε w) (h : ∀ U, 0 < R.eval U)
    (a : w ≤ 1) (b : 0 < δ) (y : δ/2 ≤ R.p.supportExponent) (o : Site c) (n : ℕ) :
    representedProbability R (failure o R δ n) ≤ exp (-(δ/2)*n) * peakRatio o R δ := by
  let μ := YM.Wilson.prior G c
  have z := failure_measurable r.labels.forced o δ n
  have l := peak_envelope r.labels.boundK a r.labels.forced b y o
  have m := (R.envelope r).integrable μ
  have q := ((R.exponentEnv r).exp.mul l).integrable μ
  have p : 0 ≤ (∫ U, R.eval U ∂μ) := integral_nonneg fun x => (h x).le
  rw [representedProbability,peakRatio,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ p
  rw [← integral_indicator z,peakIntegral,← integral_const_mul]
  apply integral_mono (m.indicator z) (q.const_mul _)
  intro U
  dsimp only
  by_cases t : U ∈ failure o R δ n
  · rw [Set.indicator_of_mem t,Rep.eval,mul_left_comm (exp (-(δ/2)*n))]
    exact mul_le_mul_of_nonneg_left (peak_failure (h U) b t).le (exp_pos _).le
  rw [Set.indicator_of_notMem t]
  exact mul_nonneg (exp_pos _).le (mul_nonneg (exp_pos _).le (peak_nonneg ..))

variable {D : YM.Family G} {m N j : ℕ}

theorem stage_failure (h : D.Makes) (b : m ≤ N) (j n : ℕ) :
    representedProbability (D.path.rep N j m) {U | ¬stableField D N m j n U} ≤
      exp (-(omissionRate D/2)*n) *
      (peakIntegral 0 (D.path.rep N j m) (omissionRate D) /
        YM.Wilson.partition G (D.side N j) (D.beta N j)) := by
  let A := D.path
  let R := A.rep N j m
  have t := h.wilson.represents N j m b
  have f : omissionRate D/2 ≤ R.p.supportExponent := by
    rw [show R.p = _ from t.vac]
    have v : (A.levels.budget 0).supportExponent ≤
        (A.levels.budget m).supportExponent := A.levels.fits.deepExp (Nat.zero_le m)
    have y := (A.levels.budget 0).exponent_pos
    change ((A.levels.budget 0).supportExponent / 2 / 2 / 4) / 2 ≤ _
    linarith
  have g := failure_estimate t.good (weight_pos h.wilson N j m b)
    (allowance_small A m) (omission_pos D) f 0 n
  rw [peakRatio,History.partition_eq _ h.wilson _ _ _ b] at g
  exact g

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.peakRatio_nonneg
#print axioms WilsonPublicCheck.Blocking.failure_estimate
#print axioms WilsonPublicCheck.Blocking.stage_failure
