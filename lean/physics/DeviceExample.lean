import math.MatrixIdle
import math.DeviceExample
import physics.OperationalRegisters

namespace Theory.DeviceExample
open Matrix QuantumOperations QuantumCone ManyTables QuantumExample QuantumSystems
open ModelOperations UnitaryActions KadisonWigner QuantumPairExample LocalExperiments
open OperationalRegisters StateAutomorphisms TableLocality ManyBitPauli
open scoped Kronecker ComplexOrder TensorProduct
noncomputable section

/-- The second bit can undergo its own unitary while the first stays idle. -/
theorem idle_either : Axioms.IdleExtensions model.tables family := by
  refine ⟨idle,?_⟩
  rintro g ⟨U,hu,rfl⟩
  let V := kr (1 : BitMat) U
  have hv : Vᴴ * V = 1 := by
    unfold V kr
    rw [conjTranspose_submatrix,submatrix_mul_equiv,conjTranspose_kronecker,
      ← mul_kronecker_mul,hu,conjTranspose_one,mul_one,one_kronecker_one,
      submatrix_one_equiv]
  refine ⟨turn V,⟨_,hv,rfl⟩,?_⟩
  intro z
  let K := kronEquiv 2 2
  have eq (t : Space 2 ⊗[ℝ] Space 2) :
      turn V (K t) = K (TensorProduct.map LinearMap.id (turn U) t) := by
    induction t with
    | zero => simp
    | add s t hs ht => rw [map_add,map_add,map_add,map_add,hs,ht]
    | tmul a b =>
      rw [TensorProduct.map_tmul]
      apply Subtype.ext
      change V * kr a.val b.val * Vᴴ = kr a.val (U * b.val * Uᴴ)
      unfold V kr
      rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,
        conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,
        conjTranspose_one,one_mul,mul_one]
  change K.symm (turn V z) = TensorProduct.map LinearMap.id (turn U) (K.symm z)
  apply K.injective
  rw [K.apply_symm_apply,← eq]
  exact congrArg (turn V) (K.apply_symm_apply z).symm

theorem devices : Devices model.tables sites pairChanges standard family := by
  refine ⟨fun n _ => normalized n,?_,fun n _ => ⟨(circuits _).mix,(circuits _).before⟩,?_,idle⟩
  · intro n hn p hp
    have h (i) : p i ∈ Set.Icc (0 : ℝ) 1 := by
      rcases hp i with e|e <;> simp [e]
    exact (consistent n hn).processing _ (family _).changes.one_mem p h
  · intro n _ j h R hr
    obtain ⟨g,hg,he⟩ := compatible n _ _ h R hr
    refine ⟨g,hg,?_⟩
    intro a ha B hb hR x hx
    have hy : (others 0 j a).IsHermitian := by
      ext u v
      simp only [others,conjTranspose_apply,of_apply,star_prod]
      exact Finset.prod_congr rfl fun k _ =>
        congrArg (fun X : BitMat => X (u k) (v k)) (ha k.val).1.isHermitian.eq
    exact he _ (PairGroup.product_mem (ha _) (ha _)) _ hb hR _ hy x
      (hx.trans (split_product h a))
end
end Theory.DeviceExample
