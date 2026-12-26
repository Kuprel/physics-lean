import math.BMNFullBasis

/-!
# The full two-loop word problem in its mode basis
-/
namespace Theory.PlaneWave.FullTrace
noncomputable section
set_option autoImplicit false

open Matrix Comparison Real Finset
variable {J : ℕ}

def kinetic (J : ℕ) (g : ℝ) (m : ℕ) := g*firstCoeff J m

def bare (J : ℕ) (g : ℝ) (m : ℕ) := kinetic J g m - kinetic J g m^2/4

def coupling (J : ℕ) (g : ℝ) (m : ℕ) := kinetic J g m * cos (angle J m)

def moment (J : ℕ) (g : ℝ) (x : Coefficients J) :=
  ∑ i : Index J, coupling J g i.val * x i

def action (J : ℕ) (g : ℝ) (x : Coefficients J) (i : Index J) :=
  bare J g i.val * x i - spacing J * coupling J g i.val * moment J g x

theorem entry (hJ : 2 ≤ J) (g : ℝ) (i j : Index J) :
    amplitude J i.val j.val g =
      (if i = j then bare J g j.val else 0) - spacing J * coupling J g i.val * coupling J g j.val := by
  rw [contact_formula hJ (within i) (within j)]
  simp only [Fin.ext_iff,bare,coupling,kinetic,spacing]
  split <;> ring

theorem act (hJ : 2 ≤ J) (g : ℝ) (x : Coefficients J) :
    project J (chain J (factor J * g) *ᵥ assemble J x) = action J g x := by
  funext i
  rw [project,assembled,dotProduct_mulVec,dotProduct_sum]
  simp only [dotProduct_smul,smul_eq_mul,← dotProduct_mulVec]
  change (∑ j, x j * amplitude J i.val j.val g) = _
  simp only [entry hJ,mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  rw [action,moment,mul_sum,mul_comm (x i)]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

def Eigen (J : ℕ) (g e : ℝ) (x : Coefficients J) :=
  ∀ i : Index J, (bare J g i.val - e)*x i = spacing J * coupling J g i.val * moment J g x

theorem action_iff (J : ℕ) (g e : ℝ) (x : Coefficients J) :
    action J g x = e • x ↔ Eigen J g e x := by
  rw [funext_iff,Eigen]
  apply forall_congr'
  intro i
  rw [action,Pi.smul_apply,smul_eq_mul]
  constructor <;> intro h <;> linear_combination h

theorem full_iff (hJ : 2 ≤ J) (g e : ℝ) :
    Actual J g e ↔ ∃ x : Coefficients J, x ≠ 0 ∧ Eigen J g e x := by
  have p (x : Coefficients J) :
      chain J (factor J * g) *ᵥ assemble J x = e • assemble J x ↔ Eigen J g e x := by
    rw [← action_iff,← act hJ]
    have k : project J (e • assemble J x) = e • x := by
      calc
        _ = e • project J (assemble J x) := by
          funext i
          exact dotProduct_smul _ _ _
        _ = _ := by rw [recover hJ]
    rw [← k]
    exact ⟨fun h => congrArg _ h,project_injective hJ ((even_assemble J x).chain _)
      ((even_assemble J x).smul _)⟩
  rw [Actual,trace_iff hJ]
  constructor
  · rintro ⟨u,nu,ev,he⟩
    refine ⟨project J u,?_,(p _).mp (by rw [complete hJ ev]; exact he)⟩
    intro a
    rw [← complete hJ ev,a,map_zero] at nu
    exact nu rfl
  rintro ⟨x,nx,he⟩
  refine ⟨assemble J x,?_,even_assemble J x,(p _).mpr he⟩
  intro a
  apply nx
  rw [← recover hJ x,a]
  funext i
  simp [project]

end
end Theory.PlaneWave.FullTrace
