import FromAxioms.ResetCAR
import FromAxioms.FermionSea

/-!
# Finite mode representations of the canonical anticommutation relations

Add one two-dimensional factor at a time. The sign on the second
diagonal block makes old generators anticommute with the new one.
The vacuum functional is evaluation in the upper block. The position
of the off-diagonal block selects an occupied or an empty orbital.
-/
namespace FromAxioms.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open FourierTransform
open NullFermion (H sea vacuum)
open scoped SchwartzMap

structure Rep where
  A : Type
  [ring : Ring A]
  [starRing : StarRing A]
  [alg : Algebra ℂ A]
  [sm : StarModule ℂ A]
  ω : A →ₗ[ℂ] ℂ
  unit : ω 1 = 1
  pos : ∀ X : A, ∃ t : ℝ, 0 ≤ t ∧ ω (star X * X) = t
  create : H →ₗ[ℂ] A

attribute [instance] Rep.ring Rep.starRing Rep.alg Rep.sm

abbrev Block (A : Type*) := Matrix (Fin 2) (Fin 2) A
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

def step (b : Bool) (X : A) (u : ℂ) : Block A :=
  if b then !![X,u • (1:A);0,-X] else !![X,0;u • (1:A),-X]

theorem step_star (b : Bool) (X : A) (u : ℂ) :
    star (step b X u) = step (!b) (star X) (conj u) := by
  ext i j
  cases b <;> fin_cases i <;> fin_cases j <;> simp [step,Matrix.star_apply,star_smul]

omit [StarRing A] [StarModule ℂ A] in
theorem step_car (b : Bool) (X Y : A) (u v : ℂ) :
    step b X u * step (!b) Y v + step (!b) Y v * step b X u =
      !![X*Y+Y*X+(u*v) • (1:A),0;0,X*Y+Y*X+(u*v) • (1:A)] := by
  ext i j
  simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two]
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp [step,smul_smul,mul_comm v u] <;> abel

omit [StarRing A] [StarModule ℂ A] in
theorem step_anti (b : Bool) (X Y : A) (u v : ℂ) (h : X*Y+Y*X=0) :
    step b X u * step b Y v + step b Y v * step b X u = 0 := by
  ext i j
  simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two]
  cases b <;> fin_cases i <;> fin_cases j <;> simp [step,h]

theorem step_top (b : Bool) (X Y : A) (u v : ℂ) :
    (step b X u * star (step b Y v)) 0 0 =
      X * star Y + (if b then u * conj v else 0) • (1:A) := by
  rw [step_star,Matrix.mul_apply,Fin.sum_univ_two]
  cases b <;> simp [step,smul_smul,mul_comm u]

def baseRep : Rep where
  A := ℂ
  ω := LinearMap.id
  unit := rfl
  pos z := ⟨Complex.normSq z,Complex.normSq_nonneg _,by
    simp [Complex.normSq_eq_conj_mul_self]⟩
  create := 0

def extendRep (M : Rep) (b : Bool) (row : H →ₗ[ℂ] ℂ) : Rep where
  A := Block M.A
  ω := { toFun := fun Z => M.ω (Z 0 0)
         map_add' := by intros; simp
         map_smul' := by intros; simp }
  unit := by simp [M.unit]
  pos X := by
    obtain ⟨s,hs,he⟩ := M.pos (X 0 0)
    obtain ⟨t,ht,hf⟩ := M.pos (X 1 0)
    refine ⟨s+t,add_nonneg hs ht,?_⟩
    simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply,he,hf]
  create := {
    toFun := fun x => step b (M.create x) (row x)
    map_add' := by
      intro u v
      ext i j
      cases b <;> fin_cases i <;> fin_cases j <;> simp [step,add_smul,add_comm]
    map_smul' := by
      intro z u
      ext i j
      cases b <;> fin_cases i <;> fin_cases j <;> simp [step,smul_smul] }


end
end FromAxioms.LocalReset
