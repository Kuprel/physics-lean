import FromAxioms.GreenContinuity

/-!
# Replacing local normal-ordered vertices by patch averages

Patches may overlap. Each patch has a mass and a probability vector on
sites. The sum of their mass distributions must recover the site weights.
-/
namespace FromAxioms.WickPatches
open Finset
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

structure Cover (w : I → ℝ) (d : J → ℝ) (p : J → I → ℝ) : Prop where
  mass : 0 ≤ d
  prob : ∀ a, 0 ≤ p a
  unit : ∀ a, ∑ i, p a i = 1
  recover : ∀ i, ∑ a, d a * p a i = w i

variable {w : I → ℝ} {d : J → ℝ} {p : J → I → ℝ}

theorem Cover.pos (h : Cover w d p) (i : I) : 0 ≤ w i := by
  rw [← h.recover i]
  exact sum_nonneg fun a _ => mul_nonneg (h.mass a) (h.prob a i)

theorem Cover.exchange (h : Cover w d p) (f : I → ℝ) :
    ∑ a, d a * ∑ i, p a i * f i = ∑ i, w i * f i := by
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,h.recover]

theorem Cover.total (h : Cover w d p) : ∑ a, d a = ∑ i, w i := by
  simpa only [mul_one,h.unit] using h.exchange (fun _ => 1)

theorem tangent (x y : ℝ) : x^4 ≤ y^4 + 4 * (x^3 * (x-y)) := by
  have a := mul_nonneg (sq_nonneg (x-y)) (add_nonneg (sq_nonneg (x+y))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg x)))
  linarith only [a]

theorem fourth (h : Cover w d p) (a : J) (f : I → ℝ) :
    (∑ i, p a i * f i)^4 ≤ ∑ i, p a i * f i ^ 4 := by
  let x := ∑ i, p a i * f i
  have q := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (tangent x (f i)) (h.prob a i)
  simp only [mul_add,mul_sub,← mul_assoc] at q
  simp only [sum_add_distrib,sum_sub_distrib,← sum_mul,h.unit,one_mul] at q
  have r : ∑ i, p a i * 4 * x^3 * f i = 4 * x^3 * x := by
    rw [show 4 * x^3 * x = 4 * x^3 * ∑ i, p a i * f i from rfl,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [r] at q
  change x^4 ≤ _
  linarith only [q]

theorem contract (h : Cover w d p) (f : I → ℝ) :
    ∑ a, d a * (∑ i, p a i * f i)^4 ≤ ∑ i, w i * f i ^ 4 := by
  rw [← h.exchange (fun i => f i^4)]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (fourth h a f) (h.mass a)

def mix (p : J → I → ℝ) (C : I → I → ℝ) (i : I) (a : J) := ∑ j, p a j * C i j
def both (p : J → I → ℝ) (C : I → I → ℝ) (a b : J) := ∑ i, p a i * mix p C i b
def form (w : I → ℝ) (d : J → ℝ) (C : I → J → ℝ) :=
  ∑ i, w i * ∑ j, d j * C i j ^ 4

theorem swap (w : I → ℝ) (d : J → ℝ) (C : I → J → ℝ) :
    form w d C = form d w (fun j i => C i j) := by
  unfold form
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem decrease (h : Cover w d p) (C : I → I → ℝ) :
    form d d (both p C) ≤ form w w C := by
  refine le_trans ?_ (show form w d (mix p C) ≤ form w w C from
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (contract h (C i)) (h.pos i))
  rw [swap,swap w d]
  exact sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (contract h (fun i => mix p C i b)) (h.mass b)

end
end FromAxioms.WickPatches

namespace FromAxioms.WickPatches
open Finset
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {w : I → ℝ} {d : J → ℝ} {p : J → I → ℝ}
variable {C : I → I → ℝ} {ε : ℝ}

def Close (w : I → ℝ) (p : J → I → ℝ) (C : I → I → ℝ) (ε : ℝ) :=
  ∀ a j k, p a j ≠ 0 → p a k ≠ 0 →
    ∑ i, w i * (C i j^3 * (C i j - C i k)) ≤ ε

theorem column (h : Cover w d p) (v : Close w p C ε) (a : J) (j : I) (b : p a j ≠ 0) :
    ∑ i, w i * C i j^4 ≤ (∑ i, w i * mix p C i a ^ 4) + 4*ε := by
  let D := fun i k => C i j^3 * (C i j - C i k)
  have q (i : I) : C i j^3 * (C i j - mix p C i a) = ∑ k, p a k * D i k := by
    have e : ∑ k, p a k * (C i j - C i k) = C i j - mix p C i a := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,h.unit,one_mul,mix]
    rw [← e,mul_sum]
    exact sum_congr rfl fun k _ => mul_left_comm _ _ _
  have r : ∑ i, w i * ∑ k, p a k * D i k ≤ ε := by
    simp_rw [mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ k, p a k * ε := by
        apply sum_le_sum
        intro k _
        have e : ∑ i, w i * (p a k * D i k) = p a k * ∑ i, w i * D i k := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => mul_left_comm _ _ _
        rw [e]
        by_cases z : p a k = 0
        · rw [z,zero_mul,zero_mul]
        exact mul_le_mul_of_nonneg_left (v a j k b z) (h.prob a k)
      _ = ε := by rw [← sum_mul,h.unit,one_mul]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ) ≤ 4)))
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← q,mul_left_comm 4,← mul_add]
  exact mul_le_mul_of_nonneg_left (tangent _ _) (h.pos i)

theorem mixed (h : Cover w d p) (v : Close w p C ε) :
    form w w C ≤ form w d (mix p C) + (∑ i, w i) * (4*ε) := by
  rw [swap,swap w d,← h.total]
  unfold form
  rw [← h.exchange (fun j => ∑ i, w i * C i j^4),sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (h.mass a)
  calc
    _ ≤ ∑ j, p a j * ((∑ i, w i * mix p C i a^4) + 4*ε) := by
      apply sum_le_sum
      intro j _
      by_cases b : p a j = 0
      · rw [b,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (column h v a j b) (h.prob a j)
    _ = _ := by rw [← sum_mul,h.unit,one_mul]

end
end FromAxioms.WickPatches

namespace FromAxioms.WickPatches
open Finset
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
open GaussianVertex (Centered)
open WickProjection (W obs contraction)
open StableTilt (Observable)
open ProbabilityTheory MeasureTheory
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
  {μ : Measure D} [IsGaussian μ]

def action (μ : Measure D) (w : I → ℝ) (X : I → StrongDual ℝ D) (x : D) :=
  ∑ i, w i * W μ (X i) x

theorem observable (μ : Measure D) [IsGaussian μ] (w : I → ℝ) (X : I → StrongDual ℝ D) :
    Observable μ (action μ w X) := by
  exact Observable.sum fun i => (Observable.const _ (w i)).mul (obs μ (X i))

theorem cross (h : Centered μ) (w : I → ℝ) (d : J → ℝ)
    (X : I → StrongDual ℝ D) (Y : J → StrongDual ℝ D) :
    (∫ x, action μ w X x * action μ d Y x ∂μ) =
      24 * form w d (fun i j => cov[X i,Y j; μ]) := by
  have e (x : D) : action μ w X x * action μ d Y x =
      ∑ i, w i * ∑ j, d j * (W μ (X i) x * W μ (Y j) x) := by
    rw [action,action,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have u (i : I) (j : J) := ((obs μ (X i)).mul (obs μ (Y j))).int.const_mul (d j)
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_finsetSum _ (fun j _ => u i j)).const_mul (w i)),form,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => u i j),mul_left_comm (24:ℝ)]
  simp_rw [integral_const_mul,contraction h]
  rw [mul_sum (a := (24:ℝ))]
  apply congrArg (w i * ·)
  apply sum_congr rfl
  intro j _
  ring

def average (p : J → I → ℝ) (X : I → StrongDual ℝ D) (a : J) : StrongDual ℝ D :=
  ∑ i, p a i • X i

omit [Fintype J] in
theorem expand (p : J → I → ℝ) (X : I → StrongDual ℝ D) (a : J) (Y : StrongDual ℝ D) :
    cov[average p X a,Y; μ] = ∑ i, p a i * cov[X i,Y; μ] := by
  have e : ⇑(average p X a) = fun x => ∑ i, p a i * X i x := by
    ext1 x
    rw [average,_root_.sum_apply]
    rfl
  have lp (i) := (IsGaussian.memLp_dual μ (X i) 2 (by simp)).const_mul (p a i)
  rw [e,covariance_fun_sum_left lp (IsGaussian.memLp_dual _ Y _ (by simp))]
  simp_rw [covariance_const_mul_left]

omit [Fintype J] in
theorem one (p : J → I → ℝ) (X : I → StrongDual ℝ D) (i : I) (a : J) :
    cov[X i,average p X a; μ] = mix p (fun i j => cov[X i,X j; μ]) i a := by
  rw [covariance_comm,expand]
  exact sum_congr rfl fun j _ => by rw [covariance_comm]

omit [Fintype J] in
theorem two (p : J → I → ℝ) (X : I → StrongDual ℝ D) (a b : J) :
    cov[average p X a,average p X b; μ] = both p (fun i j => cov[X i,X j; μ]) a b := by
  rw [expand]
  simp_rw [one]
  rfl

end
end FromAxioms.WickPatches

namespace FromAxioms.WickPatches
open Finset
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
open GaussianVertex (Centered)
open WickProjection (W obs contraction)
open StableTilt (Observable)
open ProbabilityTheory MeasureTheory
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D]
  {μ : Measure D} [IsGaussian μ]

variable {w : I → ℝ} {d : J → ℝ} {p : J → I → ℝ} {ε : ℝ}

theorem error (h : Centered μ) (u : Cover w d p) (X : I → StrongDual ℝ D)
    (c : Close w p (fun i j => cov[X i,X j; μ]) ε) :
    (∫ x, (action μ w X x - action μ d (average p X) x)^2 ∂μ) ≤
      192 * (∑ i, w i) * ε := by
  let Y := average p X
  let A := action μ w X
  let B := action μ d Y
  have a := observable μ w X
  have b := observable μ d Y
  have e (x : D) : (A x - B x)^2 = A x * A x - 2 * (A x * B x) + B x * B x := by ring
  change (∫ x, (A x - B x)^2 ∂μ) ≤ _
  simp_rw [e]
  have k := (a.mul a).int
  have l := (a.mul b).int.const_mul 2
  rw [integral_add (k.sub' l) (b.mul b).int,integral_sub k l,integral_const_mul]
  unfold Y
  rw [cross h,cross h,cross h]
  simp_rw [one,two]
  linarith only [mixed u c,decrease u (fun i j => cov[X i,X j; μ])]

open QuarticLattice (Site law grid spacing)
open BulkDistribution (point)

def Small {n : ℕ} (p : J → Site n → ℝ) (δ : ℝ) :=
  ∀ a i j, p a i ≠ 0 → p a j ≠ 0 → ‖point i - point j‖ ≤ δ

/-- One patch diameter suffices for all meshes, volumes, patch counts
and masses at least one. The error in mean square is per unit area. -/
theorem uniform {η : ℝ} (h : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {m : ℝ}, 1 ≤ m →
      ∀ {K : Type} [Fintype K] {w : Site n → ℝ} {d : K → ℝ} {p : K → Site n → ℝ},
      (∀ i, w i ≤ spacing n^2) → Cover w d p → Small p δ →
        (∫ x, (action (law n m) w (grid n m).field x -
          action (law n m) d (average p (grid n m).field) x)^2 ∂law n m) ≤
          (∑ i, w i) * η := by
  obtain ⟨δ,b,v⟩ := GreenContinuity.local_cubic (div_pos h (by norm_num : (0:ℝ) < 192))
  refine ⟨δ,b,?_⟩
  intro n m hm K inst w d p hw u s
  have hp := zero_lt_one.trans_le hm
  have t (i j : Site n) : cov[(grid n m).field i,(grid n m).field j; law n m] =
      MassiveGreen.green m j i :=
    covariance_eval_multivariateGaussian (QuarticLattice.positive n hp).inv.posSemidef i j
  refine (error (QuarticLattice.centered n m) u (grid n m).field (ε := η/192) ?_).trans_eq
    (by ring)
  intro a i j hi hj
  simp_rw [t]
  refine le_trans ?_ (v hm w hw i j (s a i j hi hj))
  apply sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _)
    (pow_nonneg (MassiveGreen.nonneg hp _ _) _)) (u.pos k)

end
end FromAxioms.WickPatches

/-!
# Approximation of local Gibbs weights in mean absolute error

Cap only the approximating exponential. The true density has a uniform
second moment at fixed area. The difference of the exponents is small
in mean square, with no exponential moment required of the patch sum.
-/
namespace FromAxioms.CappedWeight
open Filter Topology MeasureTheory Real Finset
open StableTilt (Stable Observable)
noncomputable section

theorem slope {K : ℝ} (p : 0 < K) (a b : ℝ) :
    min K (exp a) - min K (exp b) ≤ K * |a-b| := by
  rcases le_total a b with h|h
  · exact (sub_nonpos.mpr (min_le_min_left _ (exp_le_exp.mpr h))).trans
      (mul_nonneg p.le (abs_nonneg _))
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  have v := mul_le_mul_of_nonneg_left (add_one_le_exp (b-a)) (exp_pos a).le
  rw [← exp_add,add_sub_cancel] at v
  rcases le_total (exp a) K with k|k
  · rw [min_eq_right k,min_eq_right ((exp_le_exp.mpr h).trans k)]
    linarith only [v,mul_le_mul_of_nonneg_right k (sub_nonneg.mpr h)]
  rw [min_eq_left k]
  rcases le_total K (exp b) with g|g
  · rw [min_eq_left g,sub_self]
    exact mul_nonneg p.le (sub_nonneg.mpr h)
  rw [min_eq_right g]
  have u := mul_le_mul_of_nonneg_right k (exp_pos (b-a)).le
  rw [← exp_add,add_sub_cancel] at u
  linarith only [u,mul_le_mul_of_nonneg_left (add_one_le_exp (b-a)) p.le]

theorem cap {K : ℝ} (p : 0 < K) (a b : ℝ) :
    K * |exp a - min K (exp b)| ≤ exp a^2 + K^2 * |a-b| := by
  have v : |min K (exp a) - min K (exp b)| ≤ K * |a-b| := by
    rw [abs_le]
    refine ⟨?_,slope p a b⟩
    rw [neg_le,neg_sub,abs_sub_comm]
    exact slope p b a
  have h : K * |exp a - min K (exp a)| ≤ exp a^2 := by
    rcases le_total K (exp a) with k|k
    · rw [min_eq_left k,abs_of_nonneg (sub_nonneg.mpr k)]
      exact (mul_le_mul k (sub_le_self _ p.le) (sub_nonneg.mpr k) (exp_pos a).le).trans_eq
        (sq _).symm
    rw [min_eq_right k,sub_self,abs_zero,mul_zero]
    exact sq_nonneg _
  have d := abs_sub_le (exp a) (min K (exp a)) (min K (exp b))
  linarith only [h,mul_le_mul_of_nonneg_left (d.trans (add_le_add le_rfl v)) p.le]

theorem pointwise {K : ℝ} (p : 0 < K) (t x y : ℝ) :
    K * |exp (-t*x) - min K (exp (-t*y))| ≤
      exp (-(2*t)*x) + 1 + (K^2*t)^2 * (x-y)^2 := by
  have h := cap p (-t*x) (-t*y)
  rw [sq,← exp_add,show -t*x + -t*x = -(2*t)*x by ring,← mul_sub,abs_mul,abs_neg] at h
  have q := sq_nonneg (K^2 * |t| * |x-y| - 1)
  have u : (K^2*t)^2 * (x-y)^2 = (K^2 * |t| * |x-y|)^2 := by
    rw [mul_pow,mul_pow,mul_pow,sq_abs,sq_abs]
  rw [u]
  linarith only [h,q,sq_nonneg (K^2 * |t| * |x-y|)]

end
end FromAxioms.CappedWeight

namespace FromAxioms.CappedWeight
open Filter Topology MeasureTheory Real Finset
open StableTilt (Stable Observable)
noncomputable section

section
variable {D : Type} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
  {μ : Measure D} [IsProbabilityMeasure μ] {V U : D → ℝ} {K t : ℝ}

theorem integrable (h : Stable μ V) (p : 0 ≤ t) :
    Integrable (fun x => exp (-t * V x)) μ := by
  simpa only [one_mul] using h.weighted (Observable.const _ 1) p

theorem limited (u : Observable μ U) (b : 0 < K) (t : ℝ) :
    Integrable (fun x => min K (exp (-t * U x))) μ := by
  have a := u.cont
  refine Integrable.of_bound (by fun_prop) K (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (le_min b.le (exp_pos _).le)]
  exact min_le_left _ _

theorem integrated (h : Stable μ V) (u : Observable μ U) (p : 0 ≤ t) (b : 0 < K) :
    K * (∫ x, |exp (-t * V x) - min K (exp (-t * U x))| ∂μ) ≤
      QuarticPressure.partition μ V (2*t) + 1 +
      (K^2*t)^2 * (∫ x, (V x - U x)^2 ∂μ) := by
  have a := ((integrable h p).sub' (limited u b t)).abs.const_mul K
  have r := integrable h (show 0 ≤ 2*t by positivity)
  have s := ((h.toObservable.sub u).pow 2).int.const_mul ((K^2*t)^2)
  have z := integral_mono a ((r.add (integrable_const (1:ℝ))).add s)
    (fun x => pointwise b t (V x) (U x))
  simp only [Pi.add_apply] at z
  have y : Integrable (fun x => exp (-(2*t) * V x) + 1) μ := r.add (integrable_const (1:ℝ))
  rw [integral_add y s,integral_add r (integrable_const (1:ℝ)),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul] at z
  simpa only [QuarticPressure.partition,StableTilt.raw,one_mul] using z

theorem test {F : D → ℝ} {B : ℝ} (hf : Continuous F) (hb : ∀ x, |F x| ≤ B)
    (h : Stable μ V) (u : Observable μ U) (p : 0 ≤ t) (b : 0 < K) :
    |(∫ x, F x * exp (-t * V x) ∂μ) - (∫ x, F x * min K (exp (-t * U x)) ∂μ)| ≤
      B * (∫ x, |exp (-t * V x) - min K (exp (-t * U x))| ∂μ) := by
  have r := integrable h p
  have s := limited u b t
  have a : ∀ᵐ x ∂μ, ‖F x‖ ≤ B := Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hb x
  have j := r.bdd_mul hf.aestronglyMeasurable a
  have k := s.bdd_mul hf.aestronglyMeasurable a
  rw [← integral_sub j k,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (j.sub' k).abs
    ((r.sub' s).abs.const_mul B) ?_)
  intro x
  simp only [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _)

end
end
end FromAxioms.CappedWeight

namespace FromAxioms.CappedWeight
open Filter Topology MeasureTheory Real Finset
open StableTilt (Stable Observable)
noncomputable section

open QuarticLattice WickTail NelsonStability QuarticPressure
open WickPatches (Cover Small action average)
open UniformClustering (radius)
variable {m t L ε : ℝ} {n : ℕ} {w : Site n → ℝ}

theorem partition_bound (hm : 1 ≤ m) (ht : 0 ≤ t) (hs : t ≤ radius) (hw : Local w L) :
    Z m t w hw.nonneg ≤ exp (price*t*L) := by
  have a := ratio hm ht hs (le_refl (0:ℝ)) hw.nonneg hw.cell hw.nonneg
  simp only [TiltedProjection.zero,mul_one,zero_mul,zero_sub,abs_neg] at a
  simp_rw [abs_of_nonneg (mul_nonneg ht (hw.nonneg _)),← mul_sum] at a
  rw [mul_assoc]
  exact a.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hw.area ht) price_pos.le))

def coarse {J : Type} [Fintype J] (m : ℝ) (d : J → ℝ) (p : J → Site n → ℝ) :=
  action (law n m) d (average p (grid n m).field)

/-- Given an area budget and target accuracy, fix the cap first and
then the patch diameter. Both work uniformly through cutoff removal. -/
theorem uniform (ht : 0 ≤ t) (hs : 2*t ≤ radius) (hl : 0 ≤ L) (he : 0 < ε) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {n : ℕ} {m : ℝ}, 1 ≤ m → ∀ {J : Type} [Fintype J] {w : Site n → ℝ}
      {d : J → ℝ} {p : J → Site n → ℝ}, Local w L → Cover w d p → Small p δ →
        (∫ x, |exp (-t * action (law n m) w (grid n m).field x) -
          min K (exp (-t * coarse m d p x))| ∂law n m) ≤ ε := by
  let B := exp (price*(2*t)*L)
  let K := (B+2)/ε
  let A := (K^2*t)^2
  have b : 0 < B := exp_pos _
  have k : 0 < K := div_pos (by positivity) he
  have a : 0 ≤ A := sq_nonneg _
  have q : 0 < A*L+1 := by positivity
  obtain ⟨δ,r,z⟩ := WickPatches.uniform (inv_pos.mpr q)
  refine ⟨K,δ,k,r,?_⟩
  intro n m hm J inst w d p hw u s
  let V := (localGrid m w hw.nonneg).action
  let U := coarse m d p
  have c : Observable (law n m) U := WickPatches.observable _ _ _
  have h : Stable (law n m) V := (localGrid m w hw.nonneg).stable
  have x : (∫ y, (V y - U y)^2 ∂law n m) ≤ L * (A*L+1)⁻¹ :=
    (z hm hw.cell u s).trans (mul_le_mul_of_nonneg_right hw.area (inv_pos.mpr q).le)
  have e : A * (L * (A*L+1)⁻¹) ≤ 1 := by
    rw [← mul_assoc,← div_eq_mul_inv,div_le_one q]
    linarith
  apply le_of_mul_le_mul_left _ k
  refine (integrated h c ht k).trans ?_
  have j : QuarticPressure.partition (law n m) V (2*t) ≤ B :=
    partition_bound hm (by positivity) hs hw
  have y : K*ε = B+2 := div_mul_cancel₀ _ he.ne'
  rw [y]
  exact (add_le_add (add_le_add j le_rfl) ((mul_le_mul_of_nonneg_left x a).trans e)).trans_eq
    (by ring)

end
end FromAxioms.CappedWeight
