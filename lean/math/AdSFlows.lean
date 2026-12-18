import math.AdSAction

/-!
# Complete flows of both copies of the real special linear Lie algebra
-/
namespace Theory.AdSGlobal
open Matrix
open scoped Matrix.Norms.Operator Topology
noncomputable section

open NormedSpace (exp)

theorem trace_zero (M : Alg) : M.val 1 1 = -M.val 0 0 := by
  have h : M.val.trace = 0 := M.property
  simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two] at h
  linarith

theorem entry_rate {X : ℝ → Mat} {U : Mat} {t : ℝ} (h : HasDerivAt X U t)
    (i j : Fin 2) : HasDerivAt (fun s => X s i j) (U i j) t :=
  ((Matrix.entryLinearMap ℝ ℝ i j : Mat →ₗ[ℝ] ℝ).toContinuousLinearMap.hasFDerivAt
    (x := X t)).comp_hasDerivAt t h

theorem det_rate {X : ℝ → Mat} {t : ℝ} (M : Alg)
    (h : HasDerivAt X (M.val * X t) t) :
    HasDerivAt (fun s => (X s).det) 0 t := by
  simp_rw [det_fin_two]
  refine (((entry_rate h 0 0).fun_mul (entry_rate h 1 1)).sub
    ((entry_rate h 0 1).fun_mul (entry_rate h 1 0))).congr_deriv ?_
  simp only [Matrix.mul_apply,Fin.sum_univ_two,trace_zero]
  ring

theorem det_exp (M : Alg) (t : ℝ) : (exp (t • M.val)).det = 1 := by
  have h (u : ℝ) : HasDerivAt (fun v : ℝ => (exp (v • M.val)).det) 0 u :=
    det_rate M (hasDerivAt_exp_smul_const' M.val u)
  simpa using is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt)
    (fun u => (h u).deriv) t 0

def flow (M : Alg) (t : ℝ) : SL := ⟨exp (t • M.val),det_exp M t⟩

theorem flow_zero (M : Alg) : flow M 0 = 1 := Subtype.ext (by simp [flow])

theorem flow_add (M : Alg) (t u : ℝ) : flow M (t+u) = flow M t * flow M u := by
  apply Subtype.ext
  change exp ((t+u) • M.val) = exp (t • M.val) * exp (u • M.val)
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl M.val).smul_left t).smul_right u)

theorem flow_inv (M : Alg) (t : ℝ) : (flow M t)⁻¹ = flow M (-t) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← flow_add,add_neg_cancel,flow_zero]

theorem continuous_flow (M : Alg) : Continuous (flow M) := by
  apply continuous_induced_rng.mpr
  exact continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const M.val t).continuousAt

def orbit (M N : Alg) (x : SL) (t : ℝ) : SL :=
  action SL (flow M t,flow N t) x

theorem orbit_zero (M N : Alg) (x : SL) : orbit M N x 0 = x := by
  simp [orbit,flow_zero,act]

theorem orbit_add (M N : Alg) (x : SL) (t u : ℝ) :
    orbit M N x (t+u) = orbit M N (orbit M N x u) t := by
  simp only [orbit,act,flow_add]
  group

/-- The point action has velocity Mx − xN everywhere on the group. -/
theorem integrated (M N : Alg) (x : SL) (t : ℝ) :
    HasDerivAt (fun u => (orbit M N x u).val)
      (M.val * (orbit M N x t).val - (orbit M N x t).val * N.val) t := by
  have eq (u : ℝ) : (orbit M N x u).val =
      exp (u • M.val) * x.val * exp (u • (-N.val)) := by
    rw [orbit,act,flow_inv,smul_neg,← neg_smul]
    rfl
  simp_rw [eq]
  refine (((hasDerivAt_exp_smul_const' M.val t).mul_const x.val).fun_mul
    (hasDerivAt_exp_smul_const (-N.val) t)).congr_deriv ?_
  simp only [Matrix.mul_assoc,Matrix.mul_neg,sub_eq_add_neg]
  rfl

theorem infinitesimal (M N : Alg) (x : SL) :
    HasDerivAt (fun u => (orbit M N x u).val) (M.val * x.val - x.val * N.val) 0 := by
  simpa only [orbit_zero] using integrated M N x 0


end
end Theory.AdSGlobal
