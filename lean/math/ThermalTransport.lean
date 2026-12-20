import math.ThermalContinuation
import math.ThermalFrame

/-!
# Chiral transport with nonconstant coefficients

For every continuous profile solve the initial value problem on
the whole real line. The unit determinant follows from the zero
trace of the generator, on either side of the moving frame.
-/
namespace Theory.ThermalCircle.Frame
noncomputable section
set_option autoImplicit false
open Matrix AdSGlobal BTZQuotient
open scoped Matrix.Norms.Operator

def generator (right : Bool) (a : ℝ) : Mat →L[ℝ] Mat :=
  if right then (ContinuousLinearMap.mul ℝ Mat).flip (hill a).val
  else (ContinuousLinearMap.mul ℝ Mat) (hill a).val

def Transport (right : Bool) (f : ℝ → ℝ) (A : ℝ → SL) : Prop :=
  A 0 = 1 ∧ ∀ x, HasDerivAt (fun t => (A t).val) (generator right (f x) (A x).val) x

variable {A B : ℝ → SL} {f g : ℝ → ℝ}

theorem generator_cont (r : Bool) (h : Continuous f) :
    Continuous (fun t => generator r (f t)) := by
  have c : Continuous (fun t => (hill (f t)).val) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hill,h,continuous_const]
  cases r
  · exact (ContinuousLinearMap.mul ℝ Mat).continuous.comp c
  exact (ContinuousLinearMap.mul ℝ Mat).flip.continuous.comp c

theorem invariant_det {Y : ℝ → Mat} {t : ℝ} (r : Bool) (a : ℝ)
    (h : HasDerivAt Y (generator r a (Y t)) t) :
    HasDerivAt (fun s => (Y s).det) 0 t := by
  cases r
  · exact det_rate (hill a) h
  change HasDerivAt Y (Y t * (hill a).val) t at h
  simp_rw [det_fin_two]
  refine (((entry_rate h 0 0).fun_mul (entry_rate h 1 1)).sub
    ((entry_rate h 0 1).fun_mul (entry_rate h 1 0))).congr_deriv ?_
  simp [hill,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem transport (r : Bool) (h : Continuous f) : ∃! A, Transport r f A := by
  obtain ⟨Y,⟨y0,d⟩,un⟩ := LinearFlow.complete (generator_cont r h) 1
  have J (t : ℝ) : HasDerivAt (fun s => (Y s).det) 0 t :=
    invariant_det r (f t) (d t)
  have v (t) : (Y t).det = 1 := by
    simpa only [y0,det_one] using is_const_of_deriv_eq_zero
      (fun u => (J u).differentiableAt) (fun u => (J u).deriv) t 0
  let F := fun t => (⟨Y t,v t⟩ : SL)
  refine ⟨F,⟨Subtype.ext y0,d⟩,?_⟩
  rintro X ⟨x0,dx⟩
  have e := un (fun t => (X t).val) ⟨congrArg Subtype.val x0,dx⟩
  exact funext fun t => Subtype.ext (congrFun e t)

theorem Transport.first (h : Transport true f A) (t : ℝ) :
    HasDerivAt (fun s => (A s).val) ((A t).val * (hill (f t)).val) t := h.2 t

theorem Transport.second (h : Transport false g B) (t : ℝ) :
    HasDerivAt (fun s => (B s).val) ((hill (g t)).val * (B t).val) t := h.2 t

theorem flat (r : Bool) (a : ℝ) : Transport r (fun _ => a) (step a) := by
  refine ⟨step_zero _,fun t => ?_⟩
  cases r
  · exact step_left a t
  exact step_right a t

end
end Theory.ThermalCircle.Frame
