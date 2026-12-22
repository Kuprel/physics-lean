import math.QuarticPressure
import math.BulkCorrelations

/-!
# A positive spatial average at an auxiliary mass

Average both Euclidean coordinates with the massive resolvent. The
mixed covariance with the unaveraged field is exactly G(m) − G(M).
A second average only decreases it. This realizes a small-scale
regularization on the original probability space.
-/
namespace Theory.ResolventAverage
open QuarticLattice MassiveGreen GreenScales WickTail Finset
open MeasureTheory ProbabilityTheory
noncomputable section

variable {n : ℕ} {m M : ℝ}

def weights (m M : ℝ) (i k : Site n) :=
  (M^2 - m^2) * spacing n ^ 2 * green M i k

theorem pos (hm : 0 < m) (le : m ≤ M) (i : Site n) : 0 ≤ weights m M i := by
  intro k
  exact mul_nonneg (mul_nonneg (by nlinarith) (sq_nonneg _)) (nonneg (hm.trans_le le) _ _)

theorem total (hm : 0 < m) (le : m ≤ M) (i : Site n) : ∑ k, weights m M i k ≤ 1 := by
  rw [← mass (hm.trans_le le) i,mul_pow]
  simp only [weights,← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg m))
    (sq_nonneg _)) (sum_nonneg fun _ _ => nonneg (hm.trans_le le) _ _)

theorem exchange (hm : 0 < m) (le : m ≤ M) (i j : Site n) :
    ∑ k, weights m M i k * green m j k = green m i j - green M i j := by
  rw [difference hm (hm.trans_le le),mul_sum]
  apply sum_congr rfl
  intro k _
  rw [weights,mul_assoc,mul_comm (green M i k)]

def probe (m M : ℝ) (i : Site n) : StrongDual ℝ (Space n) :=
  ∑ k, weights m M i k • (grid n m).field k

theorem value (m M : ℝ) (i : Site n) (x : Space n) :
    probe m M i x = ∑ k, weights m M i k * x k := by
  rw [probe,_root_.sum_apply]
  rfl

theorem expand (m M : ℝ) (i : Site n) (Y : StrongDual ℝ (Space n)) :
    cov[probe m M i,Y; law n m] =
      ∑ k, weights m M i k * cov[(grid n m).field k,Y; law n m] := by
  let μ := law n m
  let F := (grid n m).field
  have h (k) : MemLp ⇑(F k) 2 μ := IsGaussian.memLp_dual _ _ _ (by simp)
  have e : ⇑(probe m M i) = fun x => ∑ k, weights m M i k * F k x :=
    funext (value _ _ i)
  rw [e,covariance_fun_sum_left (X := fun k x => weights m M i k * F k x)
    (fun k => (h k).const_mul _) (IsGaussian.memLp_dual _ Y _ (by simp))]
  simp only [covariance_const_mul_left,F,μ]

theorem mixed (hm : 0 < m) (le : m ≤ M) (i j : Site n) :
    cov[probe m M i,(grid n m).field j; law n m] = green m i j - green M i j := by
  rw [expand,← exchange hm le]
  apply sum_congr rfl
  intro k _
  exact congrArg (weights m M i k * ·)
    (covariance_eval_multivariateGaussian (μ := 0) (QuarticLattice.positive n hm).inv.posSemidef k j)

theorem double (hm : 0 < m) (le : m ≤ M) (i j : Site n) :
    0 ≤ cov[probe m M i,probe m M j; law n m] ∧
    cov[probe m M i,probe m M j; law n m] ≤ green m i j - green M i j := by
  have e (k : Site n) : cov[(grid n m).field k,probe m M j; law n m] =
      green m j k - green M j k := by rw [covariance_comm,mixed hm le]
  rw [expand]
  simp_rw [e]
  constructor
  · exact sum_nonneg fun k _ => mul_nonneg (pos hm le i k) (sub_nonneg.mpr (anti hm le _ _))
  rw [← exchange hm le]
  apply sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (nonneg (hm.trans_le le) j k))
    (pos hm le i k)

theorem variance (hm : 1 ≤ m) (i : Site n) (k : ℕ) :
    Var[probe m (2^k*m) i; law n m] ≤ 3072 * k := by
  rw [← covariance_self (by fun_prop)]
  exact (double (zero_lt_one.trans_le hm) (mass_le hm k) i i).2.trans (diagonal hm i k)

end
end Theory.ResolventAverage

/-!
# Approximating a local interaction by actual averages of the field

The mixed fourth contraction is subtracted twice. The contraction of
two averaged variables contributes at most one copy back. This retains
the heavy-mass error estimate with the original rather than an enlarged
probability space.
-/
namespace Theory.WickProjection
open Real MeasureTheory ProbabilityTheory Finset
open GaussianVertex StableTilt QuarticGibbs
noncomputable section

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]

def W (μ : Measure E) (X : StrongDual ℝ E) (x : E) := wick Var[X; μ] (X x)

theorem obs (μ : Measure E) [IsGaussian μ] (X : StrongDual ℝ E) :
    Observable μ (W μ X) := by
  have h := dual μ X
  exact ((h.pow 4).sub ((Observable.const _ _).mul (h.pow 2))).add (Observable.const _ _)

theorem contraction (h : Centered μ) (X Y : StrongDual ℝ E) :
    (∫ x, W μ X x * W μ Y x ∂μ) = 24 * cov[X,Y; μ] ^4 := by
  let a := 6 * Var[X; μ]
  let b := 3 * Var[X; μ] ^2
  have k (x : E) : W μ X x * W μ Y x = X x^4 * W μ Y x -
      a * (X x^2 * W μ Y x) + b * (X x^0 * W μ Y x) := by
    rw [show W μ X x = X x^4 - a * X x^2 + b from rfl]
    ring
  have z (d : ℕ) : Integrable (fun x => X x^d * W μ Y x) μ :=
    GaussianVertex.integrable μ X Y d
  obtain ⟨u,v,w⟩ := GaussianVertex.insertion h X Y
  simp_rw [k]
  rw [integral_add ((z 4).sub' ((z 2).const_mul a)) ((z 0).const_mul b),
    integral_sub (z 4) ((z 2).const_mul a),integral_const_mul,integral_const_mul]
  unfold W
  rw [w,v,u]
  ring

theorem error (h : Centered μ) (X Y U V : StrongDual ℝ E) :
    (∫ x, (W μ X x - W μ U x) * (W μ Y x - W μ V x) ∂μ) =
      24 * (cov[X,Y; μ] ^4 - cov[X,V; μ] ^4 -
        (cov[U,Y; μ] ^4 - cov[U,V; μ] ^4)) := by
  have p (L K : StrongDual ℝ E) := ((obs μ L).mul (obs μ K)).int
  simp_rw [sub_mul,mul_sub]
  rw [integral_sub ((p X Y).sub' (p X V)) ((p U Y).sub' (p U V)),
    integral_sub (p X Y) (p X V),integral_sub (p U Y) (p U V)]
  simp_rw [contraction h]
omit [BorelSpace E] in
theorem square {I : Type} [Fintype I] {F : I → E → ℝ} (p : ∀ i, Observable μ (F i))
    (w : I → ℝ) :
    (∫ x, (∑ i, w i * F i x)^2 ∂μ) =
      ∑ i, w i * ∑ j, w j * ∫ x, F i x * F j x ∂μ := by
  have k (x : E) : (∑ i, w i * F i x)^2 = ∑ i, w i * ∑ j, w j * (F i x * F j x) := by
    rw [sq,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have u (i j : I) := ((p i).mul (p j)).int.const_mul (w j)
  simp_rw [k]
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_finsetSum _ (fun j _ => u i j)).const_mul (w i))]
  apply sum_congr rfl
  intro i _
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => u i j)]
  simp_rw [integral_const_mul]

end

open QuarticLattice MassiveGreen GreenScales WickTail
open ResolventAverage (probe)
variable {n : ℕ} {m M L : ℝ} {w : Site n → ℝ}

def diff (m M : ℝ) (i : Site n) (x : Space n) :=
  W (law n m) ((grid n m).field i) x - W (law n m) (probe m M i) x

theorem observable (m M : ℝ) (i : Site n) : Observable (law n m) (diff m M i) :=
  (obs _ _).sub (obs _ _)

theorem entry (hm : 0 < m) (le : m ≤ M) (i j : Site n) :
    (∫ x, diff m M i x * diff m M j x ∂law n m) ≤
      24 * (covar n m i j ^ 4 - (covar n m i j - covar n M i j)^4) := by
  have d := ResolventAverage.double hm le i j
  have e : cov[(grid n m).field i,(grid n m).field j; law n m] = covar n m i j :=
    covariance_eval_multivariateGaussian (QuarticLattice.positive n hm).inv.posSemidef i j
  have a : cov[(grid n m).field i,probe m M j; law n m] = covar n m i j - covar n M i j := by
    rw [covariance_comm,ResolventAverage.mixed hm le]
    rfl
  unfold diff
  rw [error (centered n m),e,a,ResolventAverage.mixed hm le]
  exact mul_le_mul_of_nonneg_left (sub_le_self _
    (sub_nonneg.mpr (pow_le_pow_left₀ d.1 d.2 4))) (by norm_num)

end
end Theory.WickProjection

/-!
# Exponential decay uniform in the averaging mass

Averaging the source end of the two-point equation replaces one free
propagator by the difference of the light and heavy propagators.
The same weighted estimates therefore apply at every averaging scale.
-/
namespace Theory.AverageDecay
open Real Finset QuarticLattice MassiveGreen TorusDecay TreeConvolution
open LatticeGriffiths (two)
open UniformClustering
open ResolventAverage (weights)
noncomputable section

variable {n : ℕ} {m t M : ℝ} {w : Site n → ℝ}

def kernel (m M : ℝ) (i z : Site n) := green m i z - green M i z

theorem identity (hm : 0 < m) (ht : 0 ≤ t) (hw : ∀ z, 0 ≤ w z)
    (le : m ≤ M) (i j : Site n) :
    (∑ k, weights m M i k * two m t w hw k j) - kernel m M i j =
      -(4*t) * ∑ z, w z * (kernel m M i z * remainder m t w hw z j) := by
  have e (z : Site n) : kernel m M i z = ∑ k, weights m M i k * green m k z := by
    simp_rw [GreenScales.symmetric hm z]
    exact (ResolventAverage.exchange hm le i z).symm
  rw [e,← sum_sub_distrib]
  simp_rw [← mul_sub,resolvent hm ht hw,mul_left_comm (weights m M i _) (-(4*t)),← mul_sum]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [e,sum_mul,mul_sum]
  exact sum_congr rfl fun k _ => by ring

end
end Theory.AverageDecay

/-!
# Transferring the averaging error through the interaction

Squaring the Gibbs density doubles the coupling. A ratio of partition
functions costs at most an exponential in the physical area, uniformly
in the mesh. The observable is estimated at doubled coupling, while
the error itself is estimated in the free Gaussian law.
-/
namespace Theory.TiltedProjection
open Real MeasureTheory ProbabilityTheory Finset
open QuarticLattice StableTilt NelsonStability QuarticPressure WickTail

noncomputable section

section
variable {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {F G V : E → ℝ} {t : ℝ}

theorem cross (h : Stable μ V) (ht : 0 ≤ t) (a : Observable μ F) (b : Observable μ G) :
    raw μ V (fun x => F x * G x) t ^ 2 ≤
      raw μ V (fun x => F x ^ 2) (2*t) * (∫ x, G x ^ 2 ∂μ) := by
  let Y := fun x => F x ^ 2 * exp (-(2*t) * V x)
  let L := fun x => F x * G x * exp (-t * V x)
  have u : Integrable Y μ := h.weighted (a.pow _) (by positivity)
  have v : Integrable L μ := h.weighted (a.mul b) ht
  have p (r : ℝ) : 0 ≤ (∫ x, Y x ∂μ)*(r*r) + (2*(∫ x, L x ∂μ))*r + (∫ x, G x^2 ∂μ) := by
    have uv : Integrable (fun x => r*r*Y x + 2*r*L x) μ :=
      (u.const_mul _).add (v.const_mul _)
    rw [mul_comm _ (r*r),mul_right_comm 2,← integral_const_mul,← integral_const_mul,
      ← integral_add (u.const_mul _) (v.const_mul _),
      ← integral_add uv (b.pow 2).int]
    apply integral_nonneg
    intro x
    simp only [Pi.zero_apply,Y,L,show -(2*t)*V x = -t * V x + -t * V x by ring,exp_add]
    linarith only [sq_nonneg (r * F x * exp (-t*V x) + G x)]
  have d := discrim_le_zero p
  unfold discrim Y L at d
  unfold raw
  linarith only [d]

theorem transfer (h : Stable μ V) (ht : 0 ≤ t) (a : Observable μ F) (b : Observable μ G)
    {C D Y : ℝ} (c : partition μ V (2*t) ≤ C * partition μ V t ^ 2)
    (p : mean μ V (fun x => F x ^ 2) (2*t) ≤ D) (q : (∫ x, G x ^ 2 ∂μ) ≤ Y) :
    |mean μ V (fun x => F x * G x) t| ≤ √(D * C * Y) := by
  have z := h.partition ht
  have d := (div_le_iff₀ (h.partition (by positivity : 0 ≤ 2*t))).mp p
  have r : 0 ≤ D := le_trans (div_nonneg
    (integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (exp_pos _).le))
    (h.partition (by positivity : 0 ≤ 2*t)).le) p
  have v := d.trans (mul_le_mul_of_nonneg_left c r)
  have u : 0 ≤ (∫ x, G x ^ 2 ∂μ) := integral_nonneg fun _ => sq_nonneg _
  have j := mul_le_mul v q u (le_trans
    (integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (exp_pos _).le)) v)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,mean,div_pow,div_le_iff₀ (pow_pos z _)]
  exact ((cross h ht a b).trans j).trans_eq (by unfold partition; ring)
end

variable {n : ℕ} {m t L R : ℝ} {w v : Site n → ℝ}

theorem zero (m : ℝ) (hw : ∀ i, 0 ≤ w i) : Z m 0 w hw = 1 := by
  simp [Z,partition,raw]

def discrepancy (m : ℝ) (k : ℕ) (v : Site n → ℝ) (x : Space n) :=
  ∑ i, v i * WickProjection.diff m (2^k*m) i x

theorem observable (m : ℝ) (k : ℕ) (v : Site n → ℝ) :
    Observable (law n m) (discrepancy m k v) :=
  Observable.sum (F := fun i x => v i * WickProjection.diff m (2^k*m) i x)
    (fun i => (Observable.const _ _).mul (WickProjection.observable _ _ i))

end
end Theory.TiltedProjection
