import math.WilsonLaplace

/-!
# Differentiating an orthogonal action on a fourth-order tensor
-/

set_option autoImplicit false

namespace Theory.WilsonLaplace
noncomputable section
open Filter Topology Set WilsonJet WilsonAxes Matrix
open scoped ContDiff Matrix.Norms.Frobenius

abbrev Orthogonal := Frame Index
abbrev Square := Matrix Index Index ℝ

variable {i t : Index} {F : V → ℝ} {x : V}

def generator (t i : Index) : Square := single i t 1 - single t i 1

theorem skew (t i : Index) : star (generator t i) = -generator t i := by
  simp [generator,star_eq_conjTranspose]

def plane (t i : Index) (r : ℝ) : Orthogonal :=
  ⟨NormedSpace.exp (r • generator t i),by
    let : NormedAlgebra ℚ Square := .restrictScalars ℚ ℝ _
    apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    change star (r • generator t i) = -(r • generator t i)
    rw [star_smul,star_trivial,skew,smul_neg]⟩

theorem plane_zero (t i : Index) : (plane t i 0).val = 1 := by simp [plane]

theorem plane_diff (t i : Index) :
    HasDerivAt (fun r => (plane t i r).val) (generator t i) 0 := by
  simpa only [zero_smul,NormedSpace.exp_zero,one_mul] using!
    hasDerivAt_exp_smul_const (generator t i) (0:ℝ)

theorem plane_inv (t i : Index) (r : ℝ) :
    ((plane t i r)⁻¹).val = (plane t i (-r)).val := by
  rw [UnitaryGroup.inv_val,plane,plane]
  simp only [NormedSpace.star_exp,star_smul,star_trivial,skew,smul_neg,neg_smul]

theorem act_single (t i : Index) (x : V) :
    toEuclideanLin (single i t 1) x = x t • axis i := by
  rw [toEuclideanLin,toLpLin_apply,single_mulVec,axis_multiple,one_mul]
  rfl

theorem act_diff (t i : Index) (x : V) :
    HasDerivAt (fun r => rot (plane t i r)⁻¹ x) (x i • axis t - x t • axis i) (0:ℝ) := by
  let L : Square →L[ℝ] V := LinearMap.toContinuousLinearMap
    ((LinearMap.applyₗ' (R:=ℝ) ℝ x).comp toEuclideanLin.toLinearMap)
  have b : HasDerivAt (fun r => ((plane t i r)⁻¹).val) (-generator t i) (0:ℝ) := by
    simp only [plane_inv]
    have d := (plane_diff t i).scomp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (by simp)
    simpa [Function.comp_def] using! d
  have a : HasDerivAt (fun r => rot (plane t i r)⁻¹ x) (toEuclideanLin (-generator t i) x) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 b
  rwa [generator,neg_sub,map_sub,LinearMap.sub_apply,act_single,act_single] at a

theorem entry_diff (a : i ≠ t) (j : Index) :
    HasDerivAt (fun r => (plane t i r).val j t) (if j = i then 1 else 0) 0 := by
  let L : Square →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ j t)
  have b : HasDerivAt (fun r => (plane t i r).val j t) (generator t i j t) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 (plane_diff t i)
  simpa [generator,single_apply,a,eq_comm (a:=i) (b:=j)] using b

def contract (t i : Index) (f : Index → ℝ → ℝ) (r : ℝ) :=
  ∑ j, (plane t i r).val j t * f j r

@[simp] theorem contract_zero (t i : Index) (f : Index → ℝ → ℝ) :
    contract t i f 0 = f t 0 := by
  simp [contract,plane_zero,Matrix.one_apply]

theorem contract_diff (a : i ≠ t) {f : Index → ℝ → ℝ} {g : Index → ℝ}
    (h : ∀ j, HasDerivAt (f j) (g j) 0) :
    HasDerivAt (contract t i f) (f i 0 + g t) 0 := by
  have k := HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => (entry_diff a j).mul (h j))
  simpa only [plane_zero,Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] using! k



abbrev Tensor := Index → Index → Index → Index → ℝ

def test (t : Index) (R : Orthogonal) (Q : Tensor) :=
  ∑ j, ∑ k, (R.val j t * R.val k t) *
    (∑ l, ∑ m, (R.val l t * R.val m t) * Q j k l m)

theorem test_diff (a : i ≠ t) (Q : Tensor) :
    HasDerivAt (fun r => test t (plane t i r) Q)
      (Q i t t t + Q t i t t + Q t t i t + Q t t t i) 0 := by
  have b := contract_diff a (fun j => contract_diff a (fun k =>
    contract_diff a (fun l => contract_diff a fun m => hasDerivAt_const (0:ℝ) (Q j k l m))))
  simp only [contract_zero,add_zero] at b
  unfold contract at b
  simp only [test,Finset.mul_sum,mul_assoc,add_assoc] at b ⊢
  exact b

theorem rotate_diff (t i : Index) (h : ContDiffAt ℝ ∞ F x) :
    HasDerivAt (fun r => F (rot (plane t i r)⁻¹ x)) (x i * D t F x - x t * D i F x) 0 := by
  have e : rot (plane t i 0)⁻¹ x = x := by
    rw [rot,plane_inv,neg_zero,plane_zero,identity_apply]
  have b : DifferentiableAt ℝ F (rot (plane t i 0)⁻¹ x) := e.symm ▸ diff h
  have k := b.hasFDerivAt.comp_hasDerivAt 0 (act_diff t i x)
  simp only [e,map_sub,map_smul,smul_eq_mul] at k
  exact k

theorem rotation_law (a : i ≠ t) (h : ContDiffAt ℝ ∞ F x)
    (Q : Tensor) (eq : ∀ R : Orthogonal, F (rot R⁻¹ x) = test t R Q)
    (s : Q t i t t = Q i t t t) (b : Q t t t i = Q t t i t)
    (c : Q t t i t = Q i t t t) :
    x t * D i F x = x i * D t F x + (-4) * Q i t t t := by
  have d := rotate_diff t i h
  simp only [eq] at d
  linarith only [d.unique (test_diff a Q),s,b,c]


end
end Theory.WilsonLaplace
