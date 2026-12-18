import math.MatrixObservations
import math.LaboratoryPairs
import math.ReconstructionObstruction

namespace Theory.ReconstructionObstruction
noncomputable section
open Set Matrix StateCount Reconstruction Laboratory ManyTables
open QuantumCone QuantumOperations MatrixLabs IdentityControls LaboratoryPairs
open scoped ComplexOrder Kronecker NNReal

def devices : Dynamics labs where
  changes _ := ⊥
  onto := by
    intro n g hg
    obtain rfl : g = 1 := Submonoid.mem_bot.mp hg
    exact image_id _

abbrev O := observed devices

theorem same : O = IdentityControls.lab := by
  unfold IdentityControls.lab
  rw [← MatrixLabs.same_family]
  rfl

theorem certain (n : ℕ) : (labs.tests n).total ∈ (labs.tests n).tests := by
  change read 1 ∈ (family n).effects
  intro x hx
  rw [MatrixLabs.total,show x.val.trace = 1 from hx.2,Complex.one_re]
  exact ⟨zero_le_one,le_rfl⟩

theorem units {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : Units labs ha hb := by
  refine ⟨certain a,certain b,?_⟩
  intro z
  change read 1 (Products.slice ((kronEquiv a b).symm z) (read 1)) = read 1 z
  rw [tensor_read Matrix.isHermitian_one Matrix.isHermitian_one,LinearEquiv.apply_symm_apply]
  rw [kr,one_kronecker_one,submatrix_one_equiv]

theorem bit_nontrivial : Nontrivial (O 2).states := by
  rw [same]
  change Nontrivial (family 2).states
  have basis (i : Fin 2) : KadisonWigner.basisP i ∈ StateAutomorphisms.densities (Fin 2) := by
    suffices KadisonWigner.basisP i ∈
        (StateAutomorphisms.densities (Fin 2)).extremePoints ℝ from this.1
    rw [StateAutomorphisms.extremePoints_densities]
    exact ⟨Pi.single i 1,by simp,rfl⟩
  have cover := QuantumOperations.chart_states (Equiv.refl (Fin 2))
  obtain ⟨x,hx,h0⟩ := cover.symm.subset (basis 0)
  obtain ⟨y,hy,h1⟩ := cover.symm.subset (basis 1)
  refine ⟨⟨⟨x,hx⟩,⟨y,hy⟩,fun h => ?_⟩⟩
  have eq := h0.symm.trans ((congrArg _ (congrArg Subtype.val h)).trans h1)
  have hh := congrArg (fun X => X 0 0) eq
  norm_num [KadisonWigner.basisP_eq,Matrix.single_apply] at hh

end
end Theory.ReconstructionObstruction
