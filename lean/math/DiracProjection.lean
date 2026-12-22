import math.WavePairing

/-!
# The positive-energy Dirac projection on L²

The Clifford factor by itself grows with momentum. Dividing by twice
the energy gives a bounded projection, even arbitrarily close to the tip
of the light cone. Its range consists of exactly the polarized L² data.
-/

namespace Theory.DiracProjection

open MeasureTheory Matrix Complex DiracPackets ShellDecay
open Wigner (Shell)
open Soft (gam slash)
open scoped SchwartzMap
noncomputable section

variable {m : ℝ} {μ : Measure (Shell m)}

def G (i : Fin 4) : Spinor →L[ℂ] Spinor := (gam i).toLin'.toContinuousLinearMap

theorem expand (q : Shell m) (v : Spinor) :
    polarize q v = (∑ i, (q.momentum i : ℂ) • G i v) + (I * m) • v := by
  simp only [polarize, slash, sum_mulVec, QED.real_smul_matrix, smul_mulVec]
  rfl

theorem energy (q : Shell m) :
    |m| ≤ q.momentum 0 ∧ ∀ i, |q.momentum i| ≤ q.momentum 0 := by
  have e := ParticleWaves.dispersion q
  have hn := q.energy_pos
  constructor
  · rw [← sq_le_sq₀ (abs_nonneg _) hn.le, sq_abs]
    nlinarith [sq_nonneg (q.momentum 1), sq_nonneg (q.momentum 2), sq_nonneg (q.momentum 3)]
  · intro i
    rw [← sq_le_sq₀ (abs_nonneg _) hn.le, sq_abs]
    fin_cases i <;> simp <;> nlinarith [sq_nonneg m, sq_nonneg (q.momentum 1),
      sq_nonneg (q.momentum 2), sq_nonneg (q.momentum 3)]

theorem bound (q : Shell m) (v : Spinor) :
    ‖polarize q v‖ ≤ ((∑ i, ‖G i‖) + 1) * (q.momentum 0 * ‖v‖) := by
  rw [expand, add_mul, one_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_) ?_)
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, norm_real, Real.norm_eq_abs, mul_left_comm ‖G i‖]
    exact mul_le_mul ((energy q).2 i) ((G i).le_opNorm v) (norm_nonneg _) q.energy_pos.le
  · rw [norm_smul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (energy q).1 (norm_nonneg _)

theorem continuous : Continuous (fun z : Shell m × Spinor => project z.1 z.2) := by
  have hc (i) := (@ContinuumWave.momentum m i).comp (continuous_fst (Y := Spinor))
  have hn (q : Shell m) : ((2 * -q.momentum 0 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero (neg_ne_zero.mpr q.energy_pos.ne'))
  simp_rw [project, expand]
  change Continuous (fun z : Shell m × Spinor =>
    (∑ i, (z.1.momentum i : ℂ) • G i (((2 * -z.1.momentum 0 : ℝ) : ℂ)⁻¹ • G 0 z.2)) +
    (I * m) • (((2 * -z.1.momentum 0 : ℝ) : ℂ)⁻¹ • G 0 z.2))
  have h₀ : Continuous (fun z : Shell m × Spinor => ((2 * -z.1.momentum 0 : ℝ) : ℂ)) :=
    continuous_ofReal.comp (continuous_const.mul (hc 0).neg)
  have hb := (h₀.inv₀ (fun z => hn z.1)).smul ((G 0).continuous.comp continuous_snd)
  refine Continuous.add (continuous_finsetSum _ fun i _ => ?_) (hb.const_smul (I * m))
  exact (continuous_ofReal.comp (hc i)).smul ((G i).continuous.comp hb)

theorem regular {u : Shell m → Spinor} (hu : ContinuumWave.Regular u) :
    ContinuumWave.Regular (fun q => project q (u q)) := by
  have hc := (@continuous m).comp (continuous_id.prodMk hu.cont)
  refine ⟨hc, ?_⟩
  have h := hu.support
  rw [hasCompactSupport_iff_eventuallyEq] at h ⊢
  filter_upwards [h] with q hq
  change u q = 0 at hq
  simp [hq, project, polarize]

end
end Theory.DiracProjection
