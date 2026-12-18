import math.ControlComposition
import math.OperationModels

/-! # Available inverse maps and normalization on spanning sets -/
namespace Theory.OperationModels
open Set ModelOperations
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {O : Operations V}

theorem reversible_of_finite (fin : O.states.Finite) (span : Submodule.span ℝ O.states = ⊤) :
    Reversible O :=
  fun _ hf => finite_inverse O fin span hf

theorem composition_without_inverse :
    Sequential (degenerate.changes : Set (Module.End ℝ ℝ)) ∧ ¬ Reversible degenerate := by
  refine ⟨sequential_of_submonoid _,fun h => ?_⟩
  obtain ⟨g,_,eq,_⟩ := h 0 (by simp [degenerate])
  exact zero_ne_one ((zero_mul _).symm.trans eq : (0 : Module.End ℝ ℝ) = 1)

theorem normalized_of_spanning {P : Set V} (sp : Submodule.span ℝ P = ⊤)
    {u v : Module.Dual ℝ V} (agree : EqOn u v P) : u = v :=
  LinearMap.ext_on sp (fun x hx => agree hx)

theorem normalization_not_automatic : (0 : Module.Dual ℝ ℝ) ≠ LinearMap.id :=
  fun h => zero_ne_one (show (0:ℝ) = 1 from DFunLike.congr_fun h 1)

end Theory.OperationModels
