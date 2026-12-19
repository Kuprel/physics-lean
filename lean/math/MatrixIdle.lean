import math.DeviceExample
import math.IdlePorts
import math.LocalGates

namespace Theory.DeviceExample
open Matrix QuantumOperations QuantumCone ManyTables QuantumExample QuantumSystems
open ModelOperations UnitaryActions KadisonWigner QuantumPairExample LocalExperiments
open StateAutomorphisms TableLocality ManyBitPauli
open scoped Kronecker ComplexOrder TensorProduct
noncomputable section

/-- Independent unitary controls on two systems act on their entire
tensor table, including correlated inputs. -/
theorem tensor_control {a b : ℕ} {g : Module.End ℝ (Space a)} {h : Module.End ℝ (Space b)}
    (hg : g ∈ (family a).changes) (hh : h ∈ (family b).changes) :
    ∃ f ∈ (family (a*b)).changes, ∀ z, (kronEquiv a b).symm (f z) =
      TensorProduct.map g h ((kronEquiv a b).symm z) := by
  obtain ⟨U,hu,rfl⟩ := hg
  obtain ⟨V,hv,rfl⟩ := hh
  have unit : (kr U V)ᴴ * kr U V = 1 := by
    unfold kr
    rw [conjTranspose_submatrix,submatrix_mul_equiv,conjTranspose_kronecker,
      ← mul_kronecker_mul,hu,hv,one_kronecker_one,submatrix_one_equiv]
  refine ⟨turn (kr U V),⟨_,unit,rfl⟩,fun z => ?_⟩
  let K := kronEquiv a b
  obtain ⟨t,rfl⟩ := K.surjective z
  change K.symm (turn (kr U V) (K t)) = TensorProduct.map (turn U) (turn V) (K.symm (K t))
  rw [K.symm_apply_apply]
  apply K.injective
  rw [K.apply_symm_apply]
  induction t with
  | zero => simp
  | add s t hs ht => simp only [map_add,hs,ht]
  | tmul x y =>
    rw [TensorProduct.map_tmul]
    apply Subtype.ext
    change kr U V * kr x.val y.val * (kr U V)ᴴ = kr (U * x.val * Uᴴ) (V * y.val * Vᴴ)
    unfold kr
    rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,
      conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul]

theorem idle (n : ℕ) :
    Spectator.Idle model.tables n (family (size n)) (family (size (n+1))) :=
  fun _ hg => tensor_control hg (family 2).changes.one_mem

theorem right_idle : LocalTableActions.RightIdle model.tables family :=
  fun _ hg => tensor_control (family 2).changes.one_mem hg

/-- A compatible unitary change on a pair acts on every product
preparation with all other input factors left in place. -/
theorem pair_use (n : ℕ) :
    LocalUse model.tables sites n pairChanges standard (family (size n)) := by
  intro j h R hr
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
