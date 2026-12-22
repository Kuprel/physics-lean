import math.BulkDistribution
import physics.BulkState

/-!
# Schwartz smearings of the interacting bulk field

Use the representative of each torus site closest to zero in each
coordinate. A product weight has a uniformly summable mesh integral.
It thus controls both the total mass and the per-cell size of the
positive and negative parts of every real Schwartz test.
-/
namespace Theory.BulkDistribution
open QuarticLattice MassiveGreen Finset Filter Topology BulkState
open SmearFourth (Weak)
open BulkCorrelations (Sample)
open PolynomialComparison (X)
open scoped SchwartzMap
noncomputable section
variable {n : ℕ}

variable {t : ℝ} (ht : Weak t)

def smear (f : Test) : algebra ht :=
  field ht (samplePart f) - field ht (samplePart (-f))

theorem read (f : Test) (n : ℕ) (x : Space n) : (smear ht f).val n x = X (coeff f) x := by
  change X (part f) x - X (part (-f)) x = _
  simp only [X,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sub_mul]
  apply congrArg (· * x i)
  have h : coeff (-f) i = -coeff f i := by simp [coeff]
  rw [part,part,h]
  rcases le_total 0 (coeff f i) with a|a
  · rw [max_eq_left a,max_eq_right (neg_nonpos.mpr a),sub_zero]
  rw [max_eq_right a,max_eq_left (neg_nonneg.mpr a),zero_sub,neg_neg]

def Φ : Test →ₗ[ℝ] algebra ht where
  toFun := smear ht
  map_add' f g := by
    apply Subtype.ext
    funext n x
    change (smear ht (f+g)).val n x = (smear ht f).val n x + (smear ht g).val n x
    simp [read,X,coeff,mul_add,add_mul,sum_add_distrib]
  map_smul' a f := by
    apply Subtype.ext
    funext n x
    change (smear ht (a • f)).val n x = a * (smear ht f).val n x
    rw [read,read,X,X,mul_sum]
    apply sum_congr rfl
    intro i _
    simp [coeff]
    ring

theorem centered (f : Test) : state ht (Φ ht f) = 0 := by
  change state ht (_ - _) = 0
  rw [map_sub,BulkState.centered,BulkState.centered,sub_zero]

open PowerClustering (gauss)
open StableTilt QuarticGibbs

theorem part_bound (f : Test) (k : ℕ) :
    state ht ((field ht (samplePart f)^k)^2) ≤ envelope k f := by
  apply le_of_tendsto (BulkState.tendsto ht _)
  refine Eventually.of_forall fun n => ?_
  have b := BulkCorrelations.powers ht (samplePart f n) (k*2)
  simp only [pow_mul] at b
  exact b

theorem mono {F G : algebra ht} (p : ∀ (n : ℕ) (x : Space n), F.val n x ≤ G.val n x) :
    state ht F ≤ state ht G :=
  le_of_tendsto_of_tendsto (BulkState.tendsto ht F) (BulkState.tendsto ht G)
    (Eventually.of_forall fun n => HermiteResponse.mono (grid n 1).stable ht.1.le
      (BulkState.obs ht F n) (BulkState.obs ht G n) (p n))

theorem moments (f : Test) (k : ℕ) :
    state ht ((Φ ht f^k)^2) ≤ momentBound k f := by
  have u := mono ht (F := ((Φ ht f ^ k)^2))
    (G := ((2:ℝ)^k)^2 • (((field ht (samplePart f))^k)^2 +
      ((field ht (samplePart (-f)))^k)^2)) (fun _ _ => LocalFieldState.sub_pow_sq_le k)
  rw [map_smul,map_add,smul_eq_mul] at u
  exact u.trans (mul_le_mul_of_nonneg_left
    (add_le_add (part_bound ht f k) (part_bound ht (-f) k)) (sq_nonneg _))

theorem cs (x y : algebra ht) :
    state ht (x*y)^2 ≤ state ht (x^2)*state ht (y^2) := by
  have p (c : ℝ) : 0 ≤ state ht (x^2)+2*c*state ht (x*y)+c^2*state ht (y^2) := by
    have h := BulkState.positive ht (x+c • y)
    rw [add_sq,smul_pow,mul_smul_comm, map_add,map_add,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul] at h
    simp only [two_mul,add_mul,map_add] at h
    linarith only [h]
  rcases (BulkState.positive ht y).eq_or_lt with q|q
  · by_cases k : state ht (x*y) = 0
    · rw [k,← q]; simp
    have b := p (-(state ht (x^2)+1)/(2*state ht (x*y)))
    rw [← q,mul_zero,add_zero,show 2 * (-(state ht (x^2)+1)/(2*state ht (x*y))) *
      state ht (x*y) = -(state ht (x^2)+1) by field_simp] at b
    linarith only [b]
  have b := p (-(state ht (x*y))/state ht (y^2))
  field_simp at b
  linarith

variable {Y : Type} [TopologicalSpace Y]

def Bounded (F : Y → algebra ht) : Prop :=
  ∀ k : ℕ, ∃ g : Y → ℝ, Continuous g ∧ ∀ x, state ht ((F x^k)^2) ≤ g x

theorem Bounded.const (a : algebra ht) : Bounded ht (fun _ : Y => a) :=
  fun _ => ⟨_,continuous_const,fun _ => le_rfl⟩

theorem Bounded.mul {F G : Y → algebra ht} (u : Bounded ht F) (v : Bounded ht G) :
    Bounded ht (fun x => F x*G x) := by
  intro k
  obtain ⟨a,ha,ba⟩ := u (k*2)
  obtain ⟨b,hb,bb⟩ := v (k*2)
  refine ⟨_,ha.add hb,fun x => ?_⟩
  have p := BulkState.positive ht ((F x^k)^2 - (G x^k)^2)
  rw [sub_sq,two_mul,add_mul,map_add,map_sub,map_add] at p
  have y := ba x
  have z := bb x
  rw [pow_mul] at y z
  rw [mul_pow,mul_pow]
  change _ ≤ a x + b x
  linarith only [p,y,z,BulkState.positive ht ((F x^k)^2),BulkState.positive ht ((G x^k)^2)]

theorem Bounded.field {f : Y → Test} (h : Continuous f) :
    Bounded ht (fun y => Φ ht (f y)) :=
  fun k => ⟨_,(continuous_bound k).comp h,fun x => moments ht (f x) k⟩

theorem small {f : Y → Test} (h : Continuous f) {F : Y → algebra ht}
    (u : Bounded ht F) (x : Y) :
    Tendsto (fun y => state ht ((Φ ht (f y) - Φ ht (f x))*F y)) (𝓝 x) (𝓝 0) := by
  obtain ⟨g,hg,b⟩ := u 1
  simp only [pow_one] at b
  have k : Tendsto (fun y => Real.sqrt (momentBound 1 (f y - f x)*g y)) (𝓝 x) (𝓝 0) := by
    have a := (((continuous_bound 1).comp (h.sub (continuous_const (y := f x)))).mul hg).sqrt
    simpa only [Pi.mul_apply,Function.comp_apply,Pi.sub_apply,sub_self,zero_bound,zero_mul,Real.sqrt_zero]
      using a.tendsto x
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero (fun _ => abs_nonneg _) _ k
  intro y
  rw [← map_sub]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have p := moments ht (f y - f x) 1
  rw [pow_one] at p
  exact (cs ht _ _).trans (mul_le_mul p (b y) (BulkState.positive ht _)
    ((BulkState.positive ht _).trans p))

variable {I : Type} {f : I → Y → Test}

theorem bounded_prod (s : Finset I) (h : ∀ i, Continuous (f i)) :
    Bounded ht (fun y => ∏ i ∈ s, Φ ht (f i y)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Bounded.const (Y := Y) ht 1)
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact Bounded.mul ht (Bounded.field ht (h i)) ih

theorem insertions (s : Finset I) (h : ∀ i, Continuous (f i)) (a : algebra ht) :
    Continuous (fun y => state ht (a * ∏ i ∈ s, Φ ht (f i y))) := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simp only [prod_empty,mul_one]; exact continuous_const
  | @insert i s hi ih =>
    apply continuous_iff_continuousAt.mpr
    intro x
    have c := small ht (h i) (Bounded.mul ht (Bounded.const ht a) (bounded_prod ht s h)) x
    have p := c.add ((ih (a * Φ ht (f i x))).tendsto x)
    simp only [zero_add] at p
    simp only [prod_insert hi]
    rw [ContinuousAt,← mul_assoc a (Φ ht (f i x))]
    apply p.congr
    intro y
    simp only [← map_add]
    apply congrArg (state ht)
    ring

/-- Joint continuity for every number of insertions in the ordinary
Schwartz topology, including signed and overlapping tests. -/
theorem joint (k : ℕ) : Continuous (fun f : Fin k → Test =>
    state ht (∏ i, Φ ht (f i))) := by
  simpa only [one_mul] using insertions ht (f := fun i (f : Fin k → Test) => f i)
    univ (fun i => continuous_apply i) 1

open scoped ContDiff

theorem same (k : ℕ) : state ht (Φ ht probe ^ k) = state ht (sample ht ^ k) := by
  apply tendsto_nhds_unique_of_eventuallyEq (BulkState.tendsto ht _) (BulkState.tendsto ht _)
  filter_upwards [(eventually_ge_atTop 3).filter_mono
    ((SchwingerLimit.refines _).trans QuarticTori.large)] with n hn
  apply congrArg (SmearFourth.E (n := n) t)
  funext x
  change (smear ht probe).val n x ^ k = X (PositiveSmear.f n) x ^ k
  rw [read,funext (evaluate hn)]

theorem nonGaussian :
    state ht (Φ ht probe ^ 4) - 3*(state ht (Φ ht probe ^ 2))^2 < 0 := by
  rw [same,same]
  exact (BulkState.strict ht).1.trans_lt (BulkState.strict ht).2

end
end Theory.BulkDistribution
