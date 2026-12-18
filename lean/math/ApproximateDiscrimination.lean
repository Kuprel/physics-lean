import math.UnsharpObstruction
import math.UnsharpObservations
import math.BinaryDiscrimination
import math.BitTestLimits

namespace Theory.UnsharpLaboratory
noncomputable section
open Set Matrix QuantumOperations StateAutomorphisms KadisonWigner StateEffects
open ModelOperations MatrixControlPaths QuantumPairExample LaboratoryPairs
open scoped ComplexOrder Matrix.Norms.L2Operator NNReal

theorem impossible {n : ℕ} {x y : Space n} (hx : x ∈ (O n).states) (hy : y ∈ (O n).states)
    {e : Module.Dual ℝ (Space n)} (he : e ∈ (O n).effects) (zero : e x = 0) (one : e y = 1) :
    False := by
  rw [states] at hx hy
  change Allowed e at he
  exact zero_ne_one (((he.2 x hx y hy).1 zero).symm.trans one)

theorem failure : ¬ QuantumTheory.Reconstructed O 2 := by
  rintro ⟨C,h⟩
  obtain ⟨_,hx,_,hy,_,he,zero,one⟩ := sharp h
  exact impossible hx hy he zero one

/-- Two different actual preparations admit arbitrarily accurate
discrimination but have no exact discriminator. -/
theorem endpoints : Nontrivial (O 2).states ∧ ¬ BinaryDiscrimination.Attains (O 2) := by
  obtain ⟨x,hx,y,hy,e,he,zero,one⟩ := sharp (identifies_chart (Equiv.refl (Fin 2)))
  have valid : MapsTo e (O 2).states (Icc (0 : ℝ) 1) := by rw [states]; exact he
  rw [← states] at hx hy
  constructor
  · refine ⟨⟨⟨x,hx⟩,⟨y,hy⟩,fun eq => (zero_ne_one : (0 : ℝ) ≠ 1) ?_⟩⟩
    exact zero.symm.trans ((congrArg e (congrArg Subtype.val eq)).trans one)
  · intro attain
    apply Exists.elim (attain x hx y hy ?_)
    · rintro f ⟨hf,h0,h1⟩
      exact impossible hx hy hf h0 h1
    · intro ε hε
      obtain ⟨f,hf,close⟩ := approximation 2 e valid ε hε
      have l := (abs_lt.mp (close x hx)).2
      have r := (abs_lt.mp (close y hy)).1
      exact ⟨f,hf,by linarith,by linarith⟩

/-- Approximation alone supplies neither form of test closure. -/
theorem nonclosure :
    ¬ Reconstruction.TestLimits (O 2) ∧ ¬ BitTestLimits.ClosedTests (O 2) := by
  obtain ⟨x,hx,y,hy,e,he,zero,one⟩ := sharp (identifies_chart (Equiv.refl (Fin 2)))
  have valid : MapsTo e (O 2).states (Icc (0 : ℝ) 1) := by rw [states]; exact he
  rw [← states] at hx hy
  exact ⟨fun closed => impossible hx hy (closed e valid (approximation 2 e valid)) zero one,
    fun closed => impossible hx hy
      ((BitTestLimits.exact_iff (O 2) (approximation 2)).mp closed e valid) zero one⟩

end
end Theory.UnsharpLaboratory
