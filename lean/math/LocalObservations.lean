import math.FiniteLocality
import math.ObservedLabs

namespace Theory.FiniteData
noncomputable section
open StateCount Laboratory QuantumTheory Products
open scoped TensorProduct

variable {F : ℕ → System.{0}} (O : Family F) (d : FiniteData F)
  {a b : ℕ}

/-- Local tomography gives injectivity, and the product preparation
theorem supplies the inverse on each product of basis elements. The
joint normalization makes these inverse images have unit weight. -/
theorem product_basis (normed : WeightedPreparations O d) (prep : JointPreparations O d)
    (conditionals : PortConditioning O d) (joint : JointFrequencies O d) (separates : WeightedTomography O d)
    (ha : 1 ≤ a) (hb : 1 ≤ b) : Nonempty (ProductBasis O d a b) := by
  let L := tables (labs O d normed prep conditionals joint separates) a b ha hb
  let x := preparationBasis (weight O d normed a)
  let y := preparationBasis (weight O d normed b)
  have hx := preparationBasis_mem (weight O d normed a)
  have hy := preparationBasis_mem (weight O d normed b)
  have inj := System.injective (d.table a b) (separates.2 a b ha hb)
  let E := LinearEquiv.ofBijective (d.table a b) ⟨inj,L.onto⟩
  let z := (x.tensorProduct y).map E.symm
  have recd (i j) : d.table a b (z (i,j)) = x i ⊗ₜ[ℝ] y j := by
    change E (z (i,j)) = _
    rw [Module.Basis.map_apply,E.apply_symm_apply,Module.Basis.tensorProduct_apply]
  refine ⟨x,y,z,?_,?_,?_,recd⟩
  · rw [(normed a).2.1]
    exact hx
  · rw [(normed b).2.1]
    exact hy
  intro i j
  obtain ⟨u,hu,eq⟩ := L.prepare (x i) (hx i).1 (y j) (hy j).1
  rw [(normed _).2.1]
  refine ⟨(inj ((recd i j).trans eq.symm)).symm ▸ hu,?_⟩
  have l : d.total a (x i) = 1 := (hx i).2
  have r : d.total b (y j) = 1 := (hy j).2
  rw [← (joint.2 a b ha hb).1,recd,slice_product,l,one_smul,r]

variable {O d} (B : ProductBasis O d a b)

/-- The output port can have a different size. Even the left response
may depend on both indices. Only the right input must be preserved on
this finite list, with the outcomes on the left summed. -/
theorem ProductBasis.undisturbed (normed : WeightedPreparations O d) {c : ℕ}
    (G : (F (a*b)).Space →ₗ[ℝ] (F (c*b)).Space)
    (locality : ∀ i j, ∃ u ∈ (O c).states,
      d.table c b (G (B.z (i,j))) = u ⊗ₜ[ℝ] B.y j) :
    d.remote c b ∘ₗ G = d.remote a b := by
  apply B.z.ext
  rintro ⟨i,j⟩
  obtain ⟨u,hu,eq⟩ := locality i j
  have unit (n) (x) (hx : x ∈ (O n).states) : d.total n x = 1 := by
    rw [(normed n).2.1] at hx
    exact hx.2
  change slice (d.table c b (G (B.z (i,j)))) (d.total c) =
    slice (d.table a b (B.z (i,j))) (d.total a)
  rw [eq,B.record,slice_product,slice_product,unit _ _ hu,unit _ _ (B.left i)]

/-- Operations verified separately on the two ports commute on every
joint preparation, including those with no decomposition into a convex
mixture of product preparations. -/
theorem ProductBasis.commute (separates : WeightedTomography O d) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (G H : Module.End ℝ (F (a*b)).Space)
    (f : Module.End ℝ (F a).Space) (g : Module.End ℝ (F b).Space)
    (left : ∀ i j, d.table a b (G (B.z (i,j))) = f (B.x i) ⊗ₜ[ℝ] B.y j)
    (right : ∀ i j, d.table a b (H (B.z (i,j))) = B.x i ⊗ₜ[ℝ] g (B.y j)) :
    G ∘ₗ H = H ∘ₗ G := by
  apply B.z.ext
  rintro ⟨i,j⟩
  apply System.injective (d.table a b) (separates.2 a b ha hb)
  simp only [LinearMap.comp_apply,B.action G f LinearMap.id left,
    B.action H LinearMap.id g right,B.record,TensorProduct.map_tmul,LinearMap.id_apply]

variable (O d) (normed : WeightedPreparations O d) (prep : JointPreparations O d)
    (conditionals : PortConditioning O d) (joint : JointFrequencies O d) (separates : WeightedTomography O d)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
include normed prep conditionals joint separates ha hb

/-- One fixed finite panel of independent preparations and remote binary
tests detects every possible disturbance, for all output sizes at once.
The second conclusion verifies the criterion for a deterministic operation
on the left. No positivity assumption on entangled inputs is needed. -/
theorem finite_no_signalling :
    ∃ B : ProductBasis O d a b, ∃ (n : ℕ) (e : Fin n → (O b).effects),
      ∀ (c : ℕ) (G : (F (a*b)).Space →ₗ[ℝ] (F (c*b)).Space),
      (d.remote c b ∘ₗ G = d.remote a b ↔ ∀ i j k,
        (e k).val (d.remote c b (G (B.z (i,j)))) = (e k).val (d.remote a b (B.z (i,j)))) ∧
      ((∀ i j, ∃ u ∈ (O c).states, d.table c b (G (B.z (i,j))) = u ⊗ₜ[ℝ] B.y j) →
        d.remote c b ∘ₗ G = d.remote a b) := by
  obtain ⟨P⟩ := product_basis O d normed prep conditionals joint separates ha hb
  have span := Apart.span_tests _ (separates.1 b)
  let q := Module.Basis.ofSpan span.ge
  let p := q.reindex (q.indexEquiv (Module.finBasis ℝ (Module.Dual ℝ (F b).Space)))
  have allowed (k) : p k ∈ (O b).effects := by
    unfold p
    rw [Module.Basis.reindex_apply]
    exact Module.Basis.ofSpan_subset span.ge (Set.mem_range_self _)
  refine ⟨P,_,fun k => ⟨p k,allowed k⟩,fun c G => ⟨⟨?_,?_⟩,P.undisturbed normed G⟩⟩
  · intro h i j k
    exact congrArg (p k) (LinearMap.congr_fun h (P.z (i,j)))
  · intro h
    apply P.z.ext
    rintro ⟨i,j⟩
    apply (Module.evalEquiv ℝ _).injective
    exact p.ext (h i j)

/-- Linear operations acting on opposite ports of the same product
basis commute, even if neither operation is invertible. -/
theorem finite_commutation :
    ∃ B : ProductBasis O d a b,
      ∀ (G H : Module.End ℝ (F (a*b)).Space)
        (f : Module.End ℝ (F a).Space) (g : Module.End ℝ (F b).Space),
      (∀ i j, d.table a b (G (B.z (i,j))) = f (B.x i) ⊗ₜ[ℝ] B.y j) →
      (∀ i j, d.table a b (H (B.z (i,j))) = B.x i ⊗ₜ[ℝ] g (B.y j)) →
      G ∘ₗ H = H ∘ₗ G := by
  obtain ⟨P⟩ := product_basis O d normed prep conditionals joint separates ha hb
  exact ⟨P,P.commute separates ha hb⟩
end
end Theory.FiniteData
