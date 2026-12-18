import math.EffectReadings
import physics.LaboratoryCalibration

namespace Theory.EffectReadings
noncomputable section
open Set ModelOperations Axioms LaboratoryCalibration BitTestLimits

variable {W : Type*} [AddCommGroup W] [Module ℝ W] (O : Operations W)

theorem closure_iff (spans : Submodule.span ℝ O.states = ⊤) (a6 : BitCompleteness O) :
    ClosedTests O ↔ IsCompact (readings O '' O.effects) :=
  ⟨fun closed => compact O ((exact_iff O a6.approx).mp closed),closed_tests O spans⟩

/-- A finite menu followed by arbitrary choices of reversible settings
misses some constant probability even to arbitrary accuracy. This rules
out only the precomposition interpretation of H025. -/
theorem finite_menu {I : Type*} [Finite I] (e : I → Module.Dual ℝ W)
    (w : Module.Dual ℝ W) (norm : ∀ x ∈ O.states, w x = 1) (inhabited : O.states.Nonempty)
    (menu : ∀ f ∈ O.effects, ∃ i, ∃ g ∈ O.changes, ∀ x ∈ O.states, f x = e i (g x)) :
    ¬BitCompleteness O := by
  intro a6
  obtain ⟨x,hx⟩ := inhabited
  let Y := range fun i => e i x
  have fin : Y.Finite := finite_range _
  apply (Icc_infinite (zero_lt_one : (0:ℝ) < 1))
  apply fin.subset
  intro r hr
  rw [← fin.isClosed.closure_eq,Metric.mem_closure_iff]
  intro ε hε
  have valid : MapsTo (r • w) O.states (Icc (0:ℝ) 1) := by
    intro y hy
    simpa only [LinearMap.smul_apply,smul_eq_mul,norm y hy,mul_one] using hr
  obtain ⟨f,hf,close⟩ := a6.approx _ valid ε hε
  obtain ⟨i,g,hg,eq⟩ := menu f hf
  obtain ⟨y,hy,act⟩ := (O.onto g hg).symm.subset hx
  refine ⟨_,mem_range_self i,?_⟩
  rw [dist_comm,Real.dist_eq]
  simpa only [eq y hy,act,LinearMap.smul_apply,smul_eq_mul,norm y hy,mul_one] using close y hy
end
end Theory.EffectReadings
