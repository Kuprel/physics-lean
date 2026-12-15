import FromAxioms.OperationalRegisters
import FromAxioms.QuantumExample
import FromAxioms.ChartOrientation

/-!
# Independent devices for complex matrix systems

Check the operational rules together on the very same family. In
particular tensoring by an idle wire is verified on the original
weighted tomography map, even for correlated inputs.
-/
namespace FromAxioms.DeviceExample
open Matrix QuantumOperations QuantumCone ManyTables QuantumExample QuantumSystems
open ModelOperations UnitaryActions KadisonWigner QuantumPairExample LocalExperiments
open OperationalRegisters StateAutomorphisms TableLocality ManyBitPauli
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

theorem circuits (n : ℕ) : Readout.Circuits (family n) := by
  constructor
  · intro f hf g hg a b ha hb hab x hx
    exact convex_Icc (0 : ℝ) 1 ((family n).valid f hf hx) ((family n).valid g hg hx) ha hb hab
  · intro g hg f hf x hx
    exact (family n).valid f hf (moves _ hg hx)

theorem devices : Devices model.tables sites pairChanges standard family := by
  refine ⟨fun n _ => normalized n,?_,fun n _ => circuits _,?_,fun n _ => idle n⟩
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
end FromAxioms.DeviceExample
