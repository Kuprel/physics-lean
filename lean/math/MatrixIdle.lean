import math.DeviceExample
import math.IdleRegisters

namespace Theory.DeviceExample
open Matrix QuantumOperations QuantumCone ManyTables QuantumExample QuantumSystems
open ModelOperations UnitaryActions KadisonWigner QuantumPairExample LocalExperiments
open StateAutomorphisms TableLocality ManyBitPauli
open scoped Kronecker ComplexOrder TensorProduct
noncomputable section

theorem idle (n : ℕ) :
    Spectator.Idle model.tables n (family (size n)) (family (size (n+1))) := by
  rintro g ⟨U,hu,rfl⟩
  let V := kr U (1 : BitMat)
  have hv : Vᴴ * V = 1 := by
    unfold V kr
    rw [conjTranspose_submatrix,submatrix_mul_equiv,conjTranspose_kronecker,
      ← mul_kronecker_mul,hu,conjTranspose_one,mul_one,one_kronecker_one,
      submatrix_one_equiv]
  refine ⟨turn V,⟨_,hv,rfl⟩,?_⟩
  intro z
  let K := kronEquiv (size n) 2
  have eq (t : Space (size n) ⊗[ℝ] Space 2) :
      turn V (K t) = K (TensorProduct.map (turn U) LinearMap.id t) := by
    induction t with
    | zero => simp
    | add s t hs ht => rw [map_add,map_add,map_add,map_add,hs,ht]
    | tmul a b =>
      rw [TensorProduct.map_tmul]
      apply Subtype.ext
      change V * kr a.val b.val * Vᴴ = kr (U * a.val * Uᴴ) b.val
      unfold V kr
      rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,
        conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,
        conjTranspose_one,one_mul,mul_one]
  change K.symm (turn V z) = TensorProduct.map (turn U) LinearMap.id (K.symm z)
  apply K.injective
  rw [K.apply_symm_apply,← eq]
  exact congrArg (turn V) (K.apply_symm_apply z).symm

end
end Theory.DeviceExample
