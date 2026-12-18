import math.WeightedConsequences
import math.LaboratoryPairs

namespace Theory
noncomputable section
open Set StateCount QuantumTheory Apart Products TestCones Laboratory Reconstruction
open scoped TensorProduct

variable {F : ℕ → System.{0}} (O : Family F) (d : FiniteData F)

namespace FiniteData
variable (normed : WeightedPreparations O d) (prep : JointPreparations O d)
  (conditionals : PortConditioning O d) (joint : JointFrequencies O d) (separates : WeightedTomography O d)

def tests (n : ℕ) : TestsFor (F n) where
  tests := (O n).effects
  total := d.total n
  complement := (joint.1 n).2
  separates := separates.1 n
  valid := by
    intro e he x hx
    by_cases zero : x = 0
    · simp [zero]
    obtain ⟨y,hy,eq⟩ := normalize (weight O d normed n) hx zero
    have state : y ∈ (O n).states := (normed n).2.1.symm ▸ hy
    rw [eq,map_smul,smul_eq_mul]
    exact mul_nonneg ((normed n).1 _ hx zero).le ((O n).valid _ he state).1

def tomography : Laboratory.Tomography F :=
  fun a b ha hb => ⟨d.table a b,separates.2 a b ha hb⟩

def labs : Labs (tomography O d separates) where
  tests := tests O d normed joint separates
  odds a b ha hb := (joint.2 a b ha hb).2
  left := by
    intro a b ha hb z hz e he _ h
    obtain ⟨v,hv,hf⟩ := (conditionals a b ha hb z hz).1 e he h
    rw [(normed b).2.1] at hv
    exact ⟨v,hv,hf⟩
  right := by
    intro a b ha hb z hz f hf _ h
    obtain ⟨u,hu,he⟩ := (conditionals a b ha hb z hz).2 f hf h
    rw [(normed a).2.1] at hu
    exact ⟨u,hu,he⟩
  separate := by
    intro a b ha hb
    have inputs : Compatible (tomography O d separates a b ha hb)
        (weight O d normed a) (weight O d normed b) (O a).effects := by
      intro x hx y hy
      obtain ⟨z,hz,l,r⟩ := prep a b ha hb x (by rw [(normed a).2.1]; exact hx)
        y (by rw [(normed b).2.1]; exact hy)
      rw [(normed _).2.1] at hz
      exact ⟨z,hz.1,l,r⟩
    have present (k : ℕ) (hk : 1 ≤ k) : (base (weight O d normed k)).Nonempty := by
      have h := (normed k).2.2 hk
      rw [(normed k).2.1] at h
      exact h
    exact ⟨_,_,⟨labs_of_compatible _ _ _ _ inputs (present a ha) (present b hb)⟩⟩

local notation "L₀" => labs O d normed prep conditionals joint separates

def devices : Dynamics L₀ where
  changes n := (O n).changes
  onto := by
    intro n f hf
    have eq : (O n).states = base ((L₀).tests n).weight := (normed n).2.1
    rw [← eq]
    exact (O n).onto _ hf

local notation "D₀" => devices O d normed prep conditionals joint separates

/-- The observed states, tests and changes coincide with the input
family. No freedom to replace the tests or to add controls remains. -/
theorem same : observed D₀ = O := by
  funext n
  exact operations_eq _ _ (normed n).2.1.symm rfl rfl

theorem units {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    LaboratoryPairs.Units L₀ ha hb :=
  ⟨(joint.1 a).1,(joint.1 b).1,(joint.2 a b ha hb).1⟩

end FiniteData
end
end Theory
