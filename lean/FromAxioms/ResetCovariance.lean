import FromAxioms.ResetCAR
import FromAxioms.ResetStress

/-!
# Identifying the kernel of the occupation reset

Evaluate the CAR identity in the input state. The two single-leg
contractions are P applied to the normalized mode and its adjoint.
The mode and the contractions carry the same normalization.
-/
namespace FromAxioms.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

def ladder : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;0,0]

theorem concrete : Mode ladder := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [ladder,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply,Matrix.vecMul,dotProduct]

def amplitude (v : ℝ) : ℂ := (pulse v : ℂ) / (√mass : ℝ)

theorem kernel {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {a : A}
    (h : Mode a) (ω : A →ₗ[ℂ] ℂ) (hω : ω 1 = 1) (b : Bool)
    (K r : ℝ → ℝ) (c v w : ℝ) (X Y : A) (hx : apart a X) (hy : apart a Y)
    (hc : ω (star a*a) = c)
    (hl : ω ((X + amplitude w • star a)*a) = conj (seaPulse K r w) / (√mass : ℝ))
    (hr : ω (star a*(Y + amplitude v • a)) = seaPulse K r v / (√mass : ℝ)) :
    let Z := (X + amplitude w • star a)*(Y + amplitude v • a)
    ω (reset a b Z) - ω Z = changeKernel K r c (if b then 1 else 0) v w := by
  dsimp only
  rw [h.covariance b X Y hx hy]
  have he : ((√mass : ℝ) : ℂ)^2 = (mass : ℂ) := by
    rw [← Complex.ofReal_pow,sq_sqrt mass_pos.le]
  have hp : ((√mass : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr mass_pos).ne'
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,map_add,map_smul,
    smul_eq_mul,hc,amplitude] at hl hr ⊢
  rw [eq_sub_of_add_eq hl,eq_sub_of_add_eq hr]
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte,hω,map_zero,changeKernel,
    Complex.ofReal_add,Complex.ofReal_zero,Complex.ofReal_one,← he] <;> field_simp <;> ring


end
end FromAxioms.LocalReset
