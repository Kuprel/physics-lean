import math.PhotonStatisticsPoisson

/-!
# Converting two positive atoms into a physical count distribution

Undo the exponential weighting of each atom and divide by the same
normalization. All ratios of the factorial-scaled probabilities are
preserved exactly.
-/
namespace Theory.PhotonStatistics
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical
open UnsolvedTargets.DropletProbe (moment)
open Droplet.MomentFit (Law)


open SymmetricMoments
variable {x y u v w : ℝ}

def source (x y w : ℝ) : Measure ℝ :=
  ENNReal.ofReal w • Measure.dirac x + ENNReal.ofReal (1-w) • Measure.dirac y

theorem source_prob (x y : ℝ) (p : 0 ≤ w) (q : w ≤ 1) : IsProbabilityMeasure (source x y w) := by
  constructor
  simp only [source,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_add p (sub_nonneg.mpr q),show w+(1-w) = 1 by ring,ENNReal.ofReal_one]

theorem source_support (p : 0 ≤ x) (q : 0 ≤ y) (w : ℝ) : ∀ᵐ t ∂source x y w, 0 ≤ t := by
  apply ae_add_measure_iff.mpr
  constructor <;> apply Measure.ae_smul_measure <;> rw [ae_dirac_eq]
  · exact p
  exact q

theorem source_counts (x y : ℝ) (p : 0 ≤ w) (q : w ≤ 1) (n : ℕ) :
    counts (source x y w) n = w*poisson x n + (1-w)*poisson y n := by
  unfold counts source
  rw [integral_add_measure
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure,ENNReal.toReal_ofReal p,ENNReal.toReal_ofReal (sub_nonneg.mpr q)]

theorem adjusted (p : 0 < x) (q : 0 < y) (j : 0 < u) (k : 0 < v) :
    ∃ w Z : ℝ, 0 < w ∧ w < 1 ∧ 0 < Z ∧
      (∀ n, 0 < counts (source x y w) n) ∧
      ∀ n, data (counts (source x y w)) n = (u*x^n + v*y^n)/Z := by
  let Z := u*exp x + v*exp y
  have h : 0 < Z := by unfold Z; positivity
  let w := u*exp x/Z
  have a : 0 < w := by unfold w; positivity
  have b : w < 1 := (div_lt_one h).mpr (lt_add_of_pos_right _ (by positivity))
  have e : 1-w = v*exp y/Z := by unfold w; field_simp; unfold Z; ring
  refine ⟨w,Z,a,b,h,fun n => ?_,fun n => ?_⟩
  · rw [source_counts x y a.le b.le,e,poisson,poisson]
    positivity
  rw [data,source_counts x y a.le b.le,e,poisson,poisson,exp_neg,exp_neg]
  unfold w
  field_simp

theorem binary_counts (m : ℕ) (p : 0 < w) (q : w < 1) (t : ℝ) :
    ∃ P Z, mixed P ∧ (∀ n, 0 < P n) ∧ HasSum P 1 ∧ 0 < Z ∧
      ∀ n, data P n = powers m w t n / Z := by
  obtain ⟨d,Z,r,s,h,l,e⟩ := adjusted (exp_pos t) (exp_pos (-t))
    (mul_pos p (exp_pos (-(m*t)))) (mul_pos (sub_pos.mpr q) (exp_pos (m*t)))
  refine ⟨_,Z,⟨_,source_prob _ _ r.le s.le,source_support (exp_pos t).le (exp_pos (-t)).le _,rfl⟩,
    l,?_,h,fun n => ?_⟩
  · have a := ((poisson_sum (exp t)).mul_left d).add
      ((poisson_sum (exp (-t))).mul_left (1-d))
    rw [show d*1+(1-d)*1 = 1 by ring] at a
    exact a.congr_fun fun n => source_counts _ _ r.le s.le n
  rw [e]
  congr 1
  simp only [powers,mix,← exp_nat_mul,mul_assoc,← exp_add]
  congr 3 <;> ring

end
end Theory.PhotonStatistics
