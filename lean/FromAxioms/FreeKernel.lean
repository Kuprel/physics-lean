import FromAxioms.PlaneMesh

/-!
# The Green operator acting on Schwartz tests

A displacement of the base point shifts the argument of a test in a
single probability row. Control wraparound uniformly by the tails of
the test and its translate.
-/
namespace FromAxioms.FreeKernel
open Filter Topology MeasureTheory Finset QuarticLattice
open BulkDistribution (Plane point Test size size_pos coeff)
open BulkTransport (shift translate local_add local_sub far)
open GreenLimit (E Rotation kernel weight location)
noncomputable section
variable {n : ℕ} {m : ℝ}

def plane : E ≃L[ℝ] Plane := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ

def act (R : Rotation) : Plane ≃L[ℝ] Plane :=
  (plane.symm.trans R.toContinuousLinearEquiv).trans plane

def pull (R : Rotation) : Test →L[ℝ] Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (act R)

theorem pull_apply (R : Rotation) (f : Test) (x : Plane) : pull R f x = f (act R x) := rfl

theorem uniform (x : Plane) (g : Test) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i : Site n,
      |g (point (i + shift x n)) - g (point i + x)| ≤ ε := by
  obtain ⟨R,r⟩ := far (translate (-x) g) (half_pos hε)
  obtain ⟨S,s⟩ := far g (half_pos hε)
  have k := g.continuous.uniformContinuous_of_tendsto_cocompact g.tendsto_cocompact
  obtain ⟨δ,hδ,d⟩ := Metric.uniformContinuous_iff.mp k ε hε
  let B := 2*(max R S + (‖x‖+1))
  have p := PlaneMesh.precise x
  filter_upwards [p.norm.eventually (gt_mem_nhds (lt_add_one ‖x‖)),
    Metric.tendsto_nhds.mp p δ hδ,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)] with n b c u
  intro i
  have near (e : point (i+shift x n) = point i + point (shift x n)) :
      |g (point (i + shift x n)) - g (point i + x)| ≤ ε := by
    rw [e,← Real.dist_eq]
    exact (d (by rw [dist_add_left]; exact c)).le
  rcases le_or_gt ‖point i‖ R with z|z
  · apply near
    apply local_add
    unfold B at u
    linarith only [norm_add_le (point i) (point (shift x n)),z,u,b,le_max_left R S]
  rcases le_or_gt ‖point (i+shift x n)‖ S with w|w
  · apply near
    have y := local_sub (i+shift x n) (shift x n) (by
      unfold B at u
      linarith only [norm_sub_le (point (i+shift x n)) (point (shift x n)),w,u,b,le_max_right R S])
    rw [add_sub_cancel_right] at y
    exact (eq_sub_iff_add_eq.mp y).symm
  have t : |g (point i - -x)| ≤ ε/2 := r _ z
  rw [sub_neg_eq_add] at t
  exact (abs_sub _ _).trans ((add_le_add (s _ w) t).trans_eq (add_halves ε))

def discrete (m : ℝ) (g : Test) (i : Site n) :=
  ∑ k, weight m k * g (point (k+i))

def continuum (hm : 1 ≤ m) (g : Test) (x : Plane) :=
  ∫ y, g (plane y + x) ∂(kernel hm : Measure E)

theorem bounded (hm : 0 < m) {g : Site n → ℝ} {B : ℝ} (b : ∀ i, |g i| ≤ B) :
    |∑ i, weight m i * g i| ≤ B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i : Site n, weight m i * B := by
      apply sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (GreenLimit.pos hm _)]
      exact mul_le_mul_of_nonneg_left (b _) (GreenLimit.pos hm _)
    _ = _ := by rw [← sum_mul,GreenLimit.total hm,one_mul]

theorem row (hm : 1 ≤ m) (g : Test) (x : Plane) :
    Tendsto (fun n => discrete m g (shift x n)) atTop (𝓝 (continuum hm g x)) := by
  let u (n : ℕ) := ∑ i : Site n, weight m i * g (point i + x)
  have v : Tendsto u atTop (𝓝 (continuum hm g x)) :=
    GreenLimit.test hm (g.toBoundedContinuousFunction.compContinuous
      ⟨fun y => plane y + x,by fun_prop⟩)
  rw [Metric.tendsto_nhds]
  intro ε p
  filter_upwards [uniform x g (half_pos p),Metric.tendsto_nhds.mp v _ (half_pos p)] with n hn h
  refine (dist_triangle _ (u n) _).trans_lt ((add_lt_add_of_le_of_lt ?_ h).trans_eq (add_halves ε))
  unfold u discrete
  rw [Real.dist_eq,← sum_sub_distrib]
  simp_rw [← mul_sub]
  exact bounded (zero_lt_one.trans_le hm) hn

end
end FromAxioms.FreeKernel

namespace FromAxioms.FreeKernel
open Filter Topology MeasureTheory Finset QuarticLattice
open BulkDistribution (Plane point Test size size_pos coeff)
open BulkTransport (shift translate local_add local_sub far)
open GreenLimit (E Rotation kernel weight location)
noncomputable section
variable {n : ℕ} {m : ℝ}

def pairing (hm : 1 ≤ m) (f g : Test) :=
  ∫ x, f x * continuum hm g x

theorem decay (f : Test) (x : Plane) : (1+‖x‖)^4 * |f x| ≤ size f := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (4,0))
    (k := 4) (n := 0) le_rfl le_rfl f x
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
  exact h

theorem pair_limit (hm : 1 ≤ m) (f g : Test) :
    Tendsto (fun n => ∑ i : Site n, spacing n^2 * (f (point i) * discrete m g i)) atTop
      (𝓝 (pairing hm f g)) := by
  refine PlaneMesh.limit (F := fun _ i => f (point i) * discrete m g i)
    (g := fun x => f x * continuum hm g x)
    (mul_nonneg (size_pos f) ((norm_nonneg _).trans (g.norm_le_seminorm ℝ 0))) ?_ ?_
  · intro n i
    rw [abs_mul,← mul_assoc]
    apply mul_le_mul (decay f _) _ (abs_nonneg _) (size_pos f)
    apply bounded (zero_lt_one.trans_le hm)
    intro j
    rw [← Real.norm_eq_abs]
    exact g.norm_le_seminorm ℝ _
  intro x
  exact (f.continuous.continuousAt.tendsto.comp (PlaneMesh.precise x)).mul (row hm g x)

theorem equivariant (hm : 1 ≤ m) (R : Rotation) (g : Test) (x : Plane) :
    continuum hm (pull R g) x = continuum hm g (act R x) := by
  have v : MeasurePreserving R (kernel hm : Measure E) (kernel hm : Measure E) :=
    ⟨R.continuous.measurable,GreenLimit.invariant hm R⟩
  unfold continuum
  simp_rw [pull_apply,map_add]
  exact v.integral_comp R.toHomeomorph.measurableEmbedding (fun y => g (plane y + act R x))

theorem preserving (R : Rotation) : MeasurePreserving (act R) volume volume :=
  (WithLp.volume_preserving_ofLp ℝ ℝ).comp
    (R.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ ℝ))

theorem invariant (hm : 1 ≤ m) (R : Rotation) (f g : Test) :
    pairing hm (pull R f) (pull R g) = pairing hm f g := by
  unfold pairing
  simp_rw [pull_apply,equivariant hm]
  exact (preserving R).integral_comp (act R).toHomeomorph.measurableEmbedding
    (fun x => f x * continuum hm g x)

end
end FromAxioms.FreeKernel

namespace FromAxioms.FreeKernel
open Filter Topology MeasureTheory Finset QuarticLattice
open BulkDistribution (Plane point Test size size_pos coeff)
open BulkTransport (shift translate local_add local_sub far)
open GreenLimit (E Rotation kernel weight location)
noncomputable section
variable {n : ℕ} {m : ℝ}

open ProbabilityTheory Matrix MassiveGreen

theorem translate_green (hm : 0 < m) (i j k : Site n) :
    green m (i+k) (j+k) = green m i j := by
  let p := Equiv.addRight k
  let A := precision n m
  have e : A.submatrix p p = A := by
    ext a b
    let v (d : ℕ) : Site d := if h : d = n then h.symm ▸ k else 0
    have w : v n = k := by simp [v]
    have u : precision n 1 (a + v n) (b + v n) = precision n 1 a b :=
      (BulkSymmetry.move v).iso n a b
    rw [w] at u
    change precision n m (a+k) (b+k) = precision n m a b
    simp only [precision,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      add_left_inj,add_right_inj] at u ⊢
    exact u
  have a : A⁻¹ = A⁻¹.submatrix p p := by
    apply Matrix.inv_eq_right_inv
    conv_lhs => lhs; rw [← e]
    rw [submatrix_mul_equiv,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (QuarticLattice.positive n hm).det_pos.ne'),submatrix_one_equiv]
  exact congrArg (fun M : Matrix (Site n) (Site n) ℝ => M j i) a.symm

def field (f : Test) (n : ℕ) : StrongDual ℝ (Space n) :=
  ∑ i, coeff f i • (grid n 1).field i

theorem eval (f : Test) (n : ℕ) (x : Space n) :
    field f n x = PolynomialComparison.X (coeff f) x := by
  rw [field,_root_.sum_apply]
  rfl

theorem expand (m : ℝ) (f : Test) (Y : StrongDual ℝ (Space n)) :
    cov[field f n,Y; law n m] =
      ∑ i, coeff f i * cov[(grid n m).field i,Y; law n m] := by
  let F := (grid n m).field
  have h (i) : MemLp ⇑(F i) 2 (law n m) := IsGaussian.memLp_dual _ _ _ (by simp)
  have e : ⇑(field f n) = fun x => ∑ i, coeff f i * F i x := funext (eval f n)
  rw [e,covariance_fun_sum_left (X := fun i x => coeff f i * F i x)
    (fun i => (h i).const_mul _) (IsGaussian.memLp_dual _ Y _ (by simp))]
  simp only [covariance_const_mul_left,F]

theorem single (hm : 0 < m) (g : Test) (i : Site n) :
    m^2 * cov[(grid n m).field i,field g n; law n m] = discrete m g i := by
  rw [covariance_comm,expand]
  have c (j) : cov[(grid n m).field j,(grid n m).field i; law n m] = green m i j :=
    covariance_eval_multivariateGaussian (QuarticLattice.positive n hm).inv.posSemidef j i
  simp_rw [c]
  rw [← Equiv.sum_comp (Equiv.addRight i) (fun j => coeff g j * green m i j),mul_sum]
  apply sum_congr rfl
  intro k _
  have v := translate_green hm 0 k i
  rw [zero_add] at v
  rw [Equiv.coe_addRight,v,coeff,weight]
  ring

theorem finite (hm : 0 < m) (f g : Test) (n : ℕ) :
    m^2 * cov[field f n,field g n; law n m] =
      ∑ i : Site n, spacing n^2 * (f (point i) * discrete m g i) := by
  rw [expand,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm,single hm,coeff,mul_assoc]

def covariance (hm : 1 ≤ m) (f g : Test) := pairing hm f g / m^2

theorem limit (hm : 1 ≤ m) (f g : Test) :
    Tendsto (fun n => cov[field f n,field g n; law n m]) atTop (𝓝 (covariance hm f g)) := by
  have p := zero_lt_one.trans_le hm
  have t := (pair_limit hm f g).div_const (m^2)
  simp_rw [← finite p,mul_div_cancel_left₀ _ (pow_ne_zero _ p.ne')] at t
  exact t

/-- Arbitrary simultaneous orthogonal changes of coordinates leave the
limiting covariance unchanged, along the full sequence of square meshes. -/
theorem rotated (hm : 1 ≤ m) (R : Rotation) (f g : Test) :
    Tendsto (fun n => cov[field (pull R f) n,field (pull R g) n; law n m])
      atTop (𝓝 (covariance hm f g)) := by
  have h := limit hm (pull R f) (pull R g)
  rwa [covariance,invariant hm R] at h

end
end FromAxioms.FreeKernel
