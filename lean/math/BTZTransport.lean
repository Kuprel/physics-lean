import math.AdSFlows

/-!
# Chiral transport in the determinant-one model of AdS₃
-/
namespace Theory.BTZQuotient
open Matrix Theory.AdSGlobal Real Set
open scoped Matrix.Norms.Operator Topology
noncomputable section

/-- The first-order system for y'' = a y in the frame (y',y). -/
def hill (a : ℝ) : Alg :=
  ⟨!![0,a;1,0],show Matrix.trace !![(0:ℝ),a;1,0] = 0 by
    simp [Matrix.trace,Fin.sum_univ_two]⟩

def step (a t : ℝ) : SL := flow (hill a) t

theorem step_zero (a : ℝ) : step a 0 = 1 := flow_zero _

theorem step_add (a t u : ℝ) : step a (t+u) = step a t * step a u :=
  flow_add _ t u

theorem step_inv (a t : ℝ) : (step a t)⁻¹ = step a (-t) := flow_inv _ t

theorem step_left (a t : ℝ) : HasDerivAt (fun u => (step a u).val)
    ((hill a).val * (step a t).val) t :=
  hasDerivAt_exp_smul_const' (hill a).val t

theorem step_right (a t : ℝ) : HasDerivAt (fun u => (step a u).val)
    ((step a t).val * (hill a).val) t :=
  hasDerivAt_exp_smul_const (hill a).val t

/-- Uniqueness of transport including a zero or negative coefficient. -/
theorem transport_unique (a : ℝ) {X : ℝ → Mat} (h : X 0 = 1)
    (hd : ∀ u, HasDerivAt X ((hill a).val * X u) u) (t : ℝ) :
    (step a t).val = X t := by
  have rate (u : ℝ) :
      HasDerivAt (fun v => (step a (-v)).val * X v) 0 u := by
    refine (((step_right a (-u)).scomp u (hasDerivAt_id' u).neg).fun_mul
      (hd u)).congr_deriv ?_
    simp [Matrix.mul_assoc]
  have const := is_const_of_deriv_eq_zero (fun x => (rate x).differentiableAt)
    (fun x => (rate x).deriv) t 0
  have hi : (step a t).val * (step a (-t)).val = 1 := by
    change (step a t * step a (-t)).val = 1
    rw [← step_add,add_neg_cancel,step_zero]
    rfl
  simpa only [neg_zero,step_zero,h,show (1:SL).val = (1:Mat) from rfl,mul_one,
    ← Matrix.mul_assoc,hi,one_mul] using (congrArg ((step a t).val * ·) const).symm

def block (a c s : ℝ) : Mat := !![c,a*s;s,c]

theorem transport_formula {a : ℝ} {C S : ℝ → ℝ} (hc : C 0 = 1) (hs : S 0 = 0)
    (dc : ∀ u, HasDerivAt C (a*S u) u) (ds : ∀ u, HasDerivAt S (C u) u) (t : ℝ) :
    (step a t).val = block a (C t) (S t) := by
  have e (u : ℝ) : block a (C u) (S u) = C u • (1:Mat) + S u • (hill a).val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block,hill,mul_comm]
  apply transport_unique a (X := fun u => block a (C u) (S u))
  · rw [e, hc,hs,one_smul,zero_smul,add_zero]
  · intro u
    simp_rw [e]
    refine (((dc u).smul_const (1:Mat)).add ((ds u).smul_const (hill a).val)).congr_deriv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hill,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;> ring

/-- The limiting shear parameter stays nonzero when one chiral rate vanishes. -/
def shear (k t : ℝ) := if k = 0 then t else sinh (k*t)/k

theorem hyperbolic (k t : ℝ) :
    (step (k^2) t).val = block (k^2) (cosh (k*t)) (shear k t) := by
  refine transport_formula (C := fun z => cosh (k*z)) (S := fun z => shear k z)
    (by simp) (by simp [shear]) ?_ ?_ t
  · intro u
    refine (((hasDerivAt_id' u).const_mul k).cosh).congr_deriv ?_
    by_cases h : k = 0
    · simp [h]
    simp [shear,h]
    field_simp
  · intro u
    by_cases h : k = 0
    · simpa [shear,h] using hasDerivAt_id' u
    simp only [shear,ite_eq_right h]
    refine ((((hasDerivAt_id' u).const_mul k).sinh).div_const k).congr_deriv ?_
    field_simp

theorem parabolic (t : ℝ) :
    (step 0 t).val = !![1,0;t,1] := by simpa [shear,block] using hyperbolic 0 t

theorem elliptic (t : ℝ) :
    (step (-1/4) t).val = block (-1/4) (cos (t/2)) (2*sin (t/2)) := by
  refine transport_formula (C := fun z => cos (z/2)) (S := fun z => 2*sin (z/2))
    (by simp) (by simp) ?_ ?_ t
  · intro u
    refine (((hasDerivAt_id' u).div_const 2).cos).congr_deriv ?_
    ring
  · intro u
    refine ((((hasDerivAt_id' u).div_const 2).sin).const_mul 2).congr_deriv ?_
    ring

end
end Theory.BTZQuotient
