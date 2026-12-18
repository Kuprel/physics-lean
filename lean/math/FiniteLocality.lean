import math.FiniteLaboratories

/-!
# Local operations from a finite list of product preparations

Read the two ports using the original joint table. No choice of matrix
coordinates or identification of that table with a matrix tensor product
is required. The calibrations below concern only independent inputs.
-/
namespace Theory.FiniteData
noncomputable section
open StateCount Laboratory QuantumTheory Products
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

/-- The right-hand preparation read with the certain test on the left. -/
def remote (a b : ℕ) : (F (a*b)).Space →ₗ[ℝ] (F b).Space where
  toFun z := slice (d.table a b z) (d.total a)
  map_add' x y := by simp [slice]
  map_smul' t x := by simp [slice]

variable {O d} (B : ProductBasis O d a b)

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
end
end Theory.FiniteData
