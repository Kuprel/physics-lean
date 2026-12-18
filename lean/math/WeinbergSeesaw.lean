import math.WeinbergOperator

/-!
# Tree-level elimination of one heavy Majorana singlet

Work at zero external momentum and strip off the common 1/2 in
the symmetric mass form. Completing the square is a translation
of the heavy field. It leaves the light kinetic term unchanged at
this order. All flavour entries may be complex.
-/
namespace Theory.Weinberg
open Matrix ChargedExterior ExteriorAlgebra
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {I : Type*}

theorem linear (a b : ℂ) (u v w : Spin V) :
    bracket (a • u + b • v) w = a • bracket u w + b • bracket v w := by
  simp only [bracket,Pi.add_apply,Pi.smul_apply,map_add,map_smul,add_mul,smul_mul_assoc]
  module

def form (M : ℂ) (J N : Spin V) :=
  M • bracket N N + bracket J N + bracket N J

theorem square {M : ℂ} (hM : M ≠ 0) (J N : Spin V) :
    form M J N =
      M • bracket (N + M⁻¹ • J) (N + M⁻¹ • J) - M⁻¹ • bracket J J := by
  have e (w : Spin V) :
      bracket (N + M⁻¹ • J) w = bracket N w + M⁻¹ • bracket J w := by
    simpa only [one_smul] using linear 1 M⁻¹ N J w
  rw [e,exchange N (N + _),exchange J (N + _),e,e,smul_add,smul_add,smul_smul M,
    mul_inv_cancel₀ hM,one_smul,smul_smul M,mul_inv_cancel₀ hM,one_smul]
  unfold form
  abel

theorem eliminate {M : ℂ} (hM : M ≠ 0) (J : Spin V) :
    (∃! N, M • N + J = 0) ∧
    ∀ N, M • N + J = 0 → form M J N = -(M⁻¹ • bracket J J) := by
  have sol (N : Spin V) (h : M • N + J = 0) : N + M⁻¹ • J = 0 := by
    simpa only [smul_add,smul_smul,inv_mul_cancel₀ hM,one_smul,smul_zero] using
      congrArg (M⁻¹ • ·) h
  refine ⟨⟨-(M⁻¹ • J),?_,fun N h => eq_neg_of_add_eq_zero_left (sol N h)⟩,?_⟩
  · dsimp only
    rw [smul_neg,smul_smul,mul_inv_cancel₀ hM,one_smul,neg_add_cancel]
  · intro N h
    rw [square hM,sol N h]
    simp [bracket]

def coefficient (M : ℂ) (Y : I → ℂ) : Matrix I I ℂ := fun i j => Y i * Y j / M

theorem symmetric (M : ℂ) (Y : I → ℂ) : (coefficient M Y)ᵀ = coefficient M Y := by
  ext i j
  simp [coefficient,mul_comm]

def dirac (v : ℝ) (Y : I → ℂ) : I → ℂ := fun i => (v : ℂ) * Y i / Real.sqrt 2
def light (M : ℂ) (v : ℝ) (Y : I → ℂ) := -coefficient M (dirac v Y)

theorem mass (M : ℂ) (v : ℝ) (Y : I → ℂ) (i j : I) :
    light M v Y i j = -(v:ℂ)^2 * (Y i * Y j) / (2*M) := by
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  simp only [light,Matrix.neg_apply,coefficient,dirac,div_mul_div_comm,← sq (Real.sqrt 2 : ℂ),hs]
  ring

variable [Fintype I]

def source (Y : I → ℂ) (L : I → Pair V) (H : Scalar) :=
  ∑ i, Y i • bind (L i) H

theorem expand (X : I → Spin V) (Y : I → ℂ) (w : Spin V) :
    bracket (∑ i, Y i • X i) w = ∑ i, Y i • bracket (X i) w := by
  simp only [bracket,Finset.sum_apply,Pi.smul_apply,map_sum,map_smul,Finset.sum_mul,
    smul_mul_assoc,smul_sub,Finset.sum_sub_distrib]

theorem tree {M : ℂ} (hM : M ≠ 0) (Y : I → ℂ) (L : I → Pair V) (H : Scalar)
    (N : Spin V) (h : M • N + source Y L H = 0) :
    form M (source Y L H) N =
      -(∑ i, ∑ j, coefficient M Y i j • vertex (L i) (L j) H) := by
  rw [(eliminate hM _).2 N h]
  unfold source
  rw [expand,Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [exchange,expand,Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul,smul_smul,exchange,vertex,coefficient]
  congr 1
  ring

theorem vacuum {M : ℂ} (hM : M ≠ 0) (v : ℝ) (Y : I → ℂ) (L : I → Pair V)
    (N : Spin V) (h : M • N + source Y L ![0,(v:ℂ)/Real.sqrt 2] = 0) :
    form M (source Y L ![0,(v:ℂ)/Real.sqrt 2]) N =
      ∑ i, ∑ j, light M v Y i j • bracket (L i 0) (L j 0) := by
  rw [tree hM Y L _ N h,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [aligned,smul_smul,← neg_smul,mass,coefficient,div_pow,
    show (Real.sqrt 2 : ℂ)^2 = 2 by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring

end
end Theory.Weinberg
