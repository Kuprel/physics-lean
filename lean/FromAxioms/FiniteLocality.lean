import FromAxioms.FiniteLaboratories
import FromAxioms.PairRecords

/-!
# Local operations from a finite list of product preparations

Read the two ports using the original joint table. No choice of matrix
coordinates or identification of that table with a matrix tensor product
is required. The calibrations below concern only independent inputs.
-/
namespace FromAxioms.FiniteData
noncomputable section
open StateCount Laboratory QuantumTheory SourceNode Products
open scoped TensorProduct

variable {F : ℕ → System.{0}} (O : Family F) (d : FiniteData F)
  {a b : ℕ}

abbrev Index (S : System.{0}) := Fin (Module.finrank ℝ S.Space)

/-- A rectangular list of uncorrelated preparations that is a basis of
the joint span. All entries are actual preparations, of weight one. -/
structure ProductBasis (a b : ℕ) where
  x : Module.Basis (Index (F a)) ℝ (F a).Space
  y : Module.Basis (Index (F b)) ℝ (F b).Space
  z : Module.Basis (Index (F a) × Index (F b)) ℝ (F (a*b)).Space
  left : ∀ i, x i ∈ (O a).states
  right : ∀ j, y j ∈ (O b).states
  joint : ∀ i j, z (i,j) ∈ (O (a*b)).states
  record : ∀ i j, d.table a b (z (i,j)) = x i ⊗ₜ[ℝ] y j

/-- Local tomography gives injectivity, and the product preparation
theorem supplies the inverse on each product of basis elements. The
joint total in A6 makes these inverse images physical at unit weight. -/
theorem product_basis (a1 : A1.weighted O d) (a4 : A4.marginals O d)
    (a5 : A5.ports O d) (a6 : A6.frequencies O d) (a9 : A9.weighted O d)
    (ha : 1 ≤ a) (hb : 1 ≤ b) : Nonempty (ProductBasis O d a b) := by
  let L := tables (labs O d a1 a4 a5 a6 a9) a b ha hb
  let x := preparationBasis (weight O d a1 a)
  let y := preparationBasis (weight O d a1 b)
  have hx := preparationBasis_mem (weight O d a1 a)
  have hy := preparationBasis_mem (weight O d a1 b)
  have inj := System.injective (d.table a b) (a9.2 a b ha hb)
  let E := LinearEquiv.ofBijective (d.table a b) ⟨inj,L.onto⟩
  let z := (x.tensorProduct y).map E.symm
  have recd (i j) : d.table a b (z (i,j)) = x i ⊗ₜ[ℝ] y j := by
    change E (z (i,j)) = _
    rw [Module.Basis.map_apply,E.apply_symm_apply,Module.Basis.tensorProduct_apply]
  refine ⟨x,y,z,?_,?_,?_,recd⟩
  · rw [(a1 a).2.1]
    exact hx
  · rw [(a1 b).2.1]
    exact hy
  intro i j
  obtain ⟨u,hu,eq⟩ := L.prepare (x i) (hx i).1 (y j) (hy j).1
  rw [(a1 _).2.1]
  refine ⟨(inj ((recd i j).trans eq.symm)).symm ▸ hu,?_⟩
  have l : d.total a (x i) = 1 := (hx i).2
  have r : d.total b (y j) = 1 := (hy j).2
  rw [← (a6.2 a b ha hb).1,recd,slice_product,l,one_smul,r]

/-- The right-hand preparation read with the certain test on the left. -/
def remote (a b : ℕ) : (F (a*b)).Space →ₗ[ℝ] (F b).Space where
  toFun z := slice (d.table a b z) (d.total a)
  map_add' x y := by simp [slice]
  map_smul' t x := by simp [slice]

variable {O d} (B : ProductBasis O d a b)

/-- The output port can have a different size. Even the left response
may depend on both indices. Only the right input must be preserved on
this finite list, with the outcomes on the left summed. -/
theorem ProductBasis.undisturbed (a1 : A1.weighted O d) {c : ℕ}
    (G : (F (a*b)).Space →ₗ[ℝ] (F (c*b)).Space)
    (locality : ∀ i j, ∃ u ∈ (O c).states,
      d.table c b (G (B.z (i,j))) = u ⊗ₜ[ℝ] B.y j) :
    d.remote c b ∘ₗ G = d.remote a b := by
  apply B.z.ext
  rintro ⟨i,j⟩
  obtain ⟨u,hu,eq⟩ := locality i j
  have unit (n) (x) (hx : x ∈ (O n).states) : d.total n x = 1 := by
    rw [(a1 n).2.1] at hx
    exact hx.2
  change slice (d.table c b (G (B.z (i,j)))) (d.total c) =
    slice (d.table a b (B.z (i,j))) (d.total a)
  rw [eq,B.record,slice_product,slice_product,unit _ _ hu,unit _ _ (B.left i)]

/-- Product calibrations determine each operation on the entire span.
At this stage the maps need not preserve normalization. -/
theorem ProductBasis.action (G : Module.End ℝ (F (a*b)).Space)
    (f : Module.End ℝ (F a).Space) (g : Module.End ℝ (F b).Space)
    (cal : ∀ i j, d.table a b (G (B.z (i,j))) = f (B.x i) ⊗ₜ[ℝ] g (B.y j)) (v) :
    d.table a b (G v) = TensorProduct.map f g (d.table a b v) := by
  have h : d.table a b ∘ₗ G = TensorProduct.map f g ∘ₗ d.table a b := by
    apply B.z.ext
    rintro ⟨i,j⟩
    rw [LinearMap.comp_apply,LinearMap.comp_apply,cal,B.record,TensorProduct.map_tmul]
  exact LinearMap.congr_fun h v

/-- Operations verified separately on the two ports commute on every
joint preparation, including those with no decomposition into a convex
mixture of product preparations. -/
theorem ProductBasis.commute (a9 : A9.weighted O d) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (G H : Module.End ℝ (F (a*b)).Space)
    (f : Module.End ℝ (F a).Space) (g : Module.End ℝ (F b).Space)
    (left : ∀ i j, d.table a b (G (B.z (i,j))) = f (B.x i) ⊗ₜ[ℝ] B.y j)
    (right : ∀ i j, d.table a b (H (B.z (i,j))) = B.x i ⊗ₜ[ℝ] g (B.y j)) :
    G ∘ₗ H = H ∘ₗ G := by
  apply B.z.ext
  rintro ⟨i,j⟩
  apply System.injective (d.table a b) (a9.2 a b ha hb)
  simp only [LinearMap.comp_apply,B.action G f LinearMap.id left,
    B.action H LinearMap.id g right,B.record,TensorProduct.map_tmul,LinearMap.id_apply]

variable (O d) (a1 : A1.weighted O d) (a4 : A4.marginals O d)
    (a5 : A5.ports O d) (a6 : A6.frequencies O d) (a9 : A9.weighted O d)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
include a1 a4 a5 a6 a9 ha hb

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
  obtain ⟨P⟩ := product_basis O d a1 a4 a5 a6 a9 ha hb
  have span := Apart.span_tests _ (a9.1 b)
  let q := Module.Basis.ofSpan span.ge
  let p := q.reindex (q.indexEquiv (Module.finBasis ℝ (Module.Dual ℝ (F b).Space)))
  have allowed (k) : p k ∈ (O b).effects := by
    unfold p
    rw [Module.Basis.reindex_apply]
    exact Module.Basis.ofSpan_subset span.ge (Set.mem_range_self _)
  refine ⟨P,_,fun k => ⟨p k,allowed k⟩,fun c G => ⟨⟨?_,?_⟩,P.undisturbed a1 G⟩⟩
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
  obtain ⟨P⟩ := product_basis O d a1 a4 a5 a6 a9 ha hb
  exact ⟨P,P.commute a9 ha hb⟩

end
end FromAxioms.FiniteData
