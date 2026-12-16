import FromAxioms.CalibratedPair

/-!
# Pair calibration on a finite set of actual preparations

A spanning list can be chosen from the physical pair states, without
assuming normalized product states exist. Match the four joint cells to
local tomography just on this list. A5 then fixes the weight everywhere.
Independent preparations in the cone give physical products with the
required probabilities.
-/
namespace FromAxioms.Laboratory
noncomputable section
open StateCount WeightedReachability

variable {A : System} (w : Apart.Weight A)

def preparationBasis : Module.Basis (Fin (Module.finrank ℝ A.Space)) ℝ A.Space :=
  let b := Module.Basis.ofSpan (base_spans w).ge
  b.reindex (b.indexEquiv (Module.finBasis ℝ A.Space))

theorem preparationBasis_mem (i) : preparationBasis w i ∈ Apart.base w := by
  unfold preparationBasis
  rw [Module.Basis.reindex_apply]
  exact Module.Basis.ofSpan_subset (base_spans w).ge (Set.mem_range_self _)

end
end FromAxioms.Laboratory

namespace FromAxioms.PairRecords
noncomputable section
open Set StateCount Laboratory Reconstruction CompleteReadouts WeightedReachability
open scoped TensorProduct

variable {F : ℕ → StateCount.System} {T : Tomography F} {L : Labs T}
  (D : Dynamics L) (X : Complete (observed D 2) 2) (J : Joint X X (observed D 4))

local notation "B" => StateCount.System.Space (F 2)
local notation "P" => StateCount.System.Space (F 4)

abbrev probes (L : Labs T) := preparationBasis (L.tests 4).weight

theorem prepared (i) : probes L i ∈ (observed D 4).states :=
  preparationBasis_mem (L.tests 4).weight i

def cell (i j : Fin 2) : Module.Dual ℝ P :=
  TensorProduct.dualDistrib ℝ B B (X.p i ⊗ₜ[ℝ] X.p j) ∘ₗ (Laboratory.pair L).table

def Matches : Prop :=
  ∀ k i j, J.E.both ⟨_,prepared D k⟩ i j = cell D X i j (probes L k)

theorem everywhere (matchCells : Matches D X J) (z : (observed D 4).states) (i j) :
    J.E.both z i j = cell D X i j z.val := by
  let t := (true,true)
  let p := Complex.reCLM.toLinearMap.comp
    ((Matrix.entryLinearMap ℝ ℂ t t).comp (J.table i j))
  have eq : p = cell D X i j := (probes L).ext fun k =>
    (J.both ⟨_,prepared D k⟩ i j).trans (matchCells k i j)
  exact (J.both z i j).symm.trans (LinearMap.congr_fun eq z.val)

theorem weight (matchCells : Matches D X J) :
    (L.tests 4).total = ∑ t : Fin 2 × Fin 2, cell D X t.1 t.2 := by
  apply LinearMap.ext_on (base_spans (L.tests 4).weight)
  intro z hz
  have h := normalized X X J ⟨z,hz⟩
  rw [LinearMap.sum_apply,show (L.tests 4).total z = 1 from hz.2]
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => everywhere D X J matchCells ⟨z,hz⟩ _ _

theorem products (matchCells : Matches D X J) : CalibratedPair.Products D X J := by
  intro x hx y hy
  obtain ⟨z,hz,h⟩ := Laboratory.independent L 2 2 (by decide) (by decide) x hx.1 y hy.1
  have odds (i j) : cell D X i j z = X.p i x * X.p j y := by
    change TensorProduct.dualDistrib ℝ B B (X.p i ⊗ₜ[ℝ] X.p j)
      ((T 2 2 (by decide) (by decide)).table z) = _
    rw [h,TensorProduct.dualDistrib_apply]
  have unit : (L.tests 4).total z = 1 := by
    rw [weight D X J matchCells,LinearMap.sum_apply,Fintype.sum_prod_type]
    simp only [odds,← Finset.mul_sum,X.total _ hy,mul_one,X.total _ hx]
  exact ⟨⟨z,hz,unit⟩,h,fun i j => (everywhere D X J matchCells _ i j).trans (odds i j)⟩

end
end FromAxioms.PairRecords
