import math.FluxWaves
import math.FluxCutoff

/-!
# The Hermitian product on the physical position disk

The weight comes from the curvature equation. Angular orthogonality
holds at every cutoff, with no condition on the behavior of
holomorphic functions outside the position disk.
-/
namespace Theory.Droplet.Flux.Position
noncomputable section
set_option autoImplicit false
open MeasureTheory Complex PlaneGaussian Husimi
open scoped ComplexConjugate

def gram (N : ℕ) (K : ℝ → ℝ) (g f : ℂ → ℂ) :=
  ∫ z in domain N, conj (g z) * f z * (metric N K z : ℂ)

def test (N : ℕ) (K : ℝ → ℝ) (g f A : ℂ → ℂ) :=
  gram N K g (fun z => A z * f z)

def overlap (N m n : ℕ) := ∫ z in domain N, mixed m n z

variable {N k l m n : ℕ} {K : ℝ → ℝ} {f g : ℂ → ℂ}

theorem gram_scale {v w : ℂ → ℂ} {c d : ℂ}
    (p : Set.EqOn g (fun z => c * v z) (domain N))
    (s : Set.EqOn f (fun z => d * w z) (domain N)) (K : ℝ → ℝ) :
    gram N K g f = conj c * d * gram N K v w := by
  rw [gram,gram,← integral_const_mul]
  apply setIntegral_congr_fun (show MeasurableSet (domain N) from measurableSet_ball)
  intro z hz
  dsimp only
  rw [p hz,s hz,map_mul]
  ring

theorem test_scale {v w : ℂ → ℂ} {c d : ℂ}
    (p : Set.EqOn g (fun z => c * v z) (domain N))
    (s : Set.EqOn f (fun z => d * w z) (domain N)) (K : ℝ → ℝ) (A : ℂ → ℂ) :
    test N K g f A = conj c * d * test N K v w A := by
  apply gram_scale p
  intro z hz
  dsimp only
  rw [s hz,mul_left_comm]

theorem overlap_diag (N m : ℕ) : overlap N m m = mass N m := by
  rw [overlap,mass,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with z
  rw [mixed,← mul_pow,← normSq_eq_conj_mul_self,normSq_eq_norm_sq,weightAt,
    pow_mul,ofReal_mul]
  simp only [ofReal_pow]

theorem overlap_rotate (N m n : ℕ) (t : ℝ) :
    conj (phase t)^m * phase t^n * overlap N m n = overlap N m n := by
  let R := rotation (Circle.exp t)
  let f := (domain N).indicator (mixed m n)
  rw [overlap,← integral_indicator (show MeasurableSet (domain N) from measurableSet_ball),
    ← integral_const_mul]
  refine Eq.trans ?_ (R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding f)
  apply integral_congr_ae
  filter_upwards with z
  have e : R z ∈ domain N ↔ z ∈ domain N := by
    simp only [domain,Metric.mem_ball,dist_zero_right,R.norm_map]
  unfold f
  by_cases h : z ∈ domain N
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem (e.mpr h),mixed,mixed,gaussian,
      gaussian,R.norm_map]
    change _ = conj (phase t * z)^m * (phase t * z)^n * _
    rw [map_mul,mul_pow,mul_pow]
    ring
  rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt e.mp h),mul_zero]

theorem overlap_zero (N : ℕ) (h : m ≠ n) : overlap N m n = 0 := by
  have d : HasDerivAt phase I 0 := by
    simpa [phase] using! (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const I).cexp)
  have e := (((d.star.pow m).mul (d.pow n)).mul_const (overlap N m n)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun t => (overlap_rotate N m n t).symm))
  have t := e.unique (hasDerivAt_const (0:ℝ) (overlap N m n))
  simp [phase] at t
  have a : ((n:ℂ)-m) * I ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)) I_ne_zero
  exact t.resolve_left fun eq => a (by linear_combination eq)

theorem Regular.gram_pow (h : Regular N K) (hn : 0 < N) (m n : ℕ) :
    gram N K (fun z => z^m) (fun z => z^n) = (Real.exp (-K 0):ℂ) * overlap N m n := by
  rw [gram,overlap,← integral_const_mul]
  apply setIntegral_congr_fun (show MeasurableSet (domain N) from measurableSet_ball)
  intro z hz
  dsimp only
  rw [h.weight hn hz,map_pow,mixed,ofReal_mul]
  ring

theorem Regular.diag (h : Regular N K) (hn : 0 < N) (k : ℕ) :
    gram N K (wave N k) (wave N k) = ((Real.exp (-K 0) * mass N (N-k):ℝ):ℂ) := by
  unfold wave
  rw [h.gram_pow hn,overlap_diag,ofReal_mul]

theorem Regular.orthogonal (h : Regular N K) (hn : 0 < N) (hk : k ≤ N) (hl : l ≤ N)
    (u : k ≠ l) (p : Eigen N k g) (s : Eigen N l f) : gram N K g f = 0 := by
  obtain ⟨c,hc⟩ := p.unique hn hk
  obtain ⟨d,hd⟩ := s.unique hn hl
  rw [gram_scale hc hd]
  unfold wave
  rw [h.gram_pow hn,overlap_zero N (by omega),mul_zero,mul_zero]

end
end Theory.Droplet.Flux.Position
