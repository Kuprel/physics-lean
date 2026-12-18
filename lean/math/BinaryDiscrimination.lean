import math.ReconstructionInputs
import math.OrderedLaboratories

/-!
# Exact discrimination of two preparations

Only the following special case of optimizing a binary experiment is
needed for the bit geometry. When two preparations can be distinguished
with arbitrarily small error, some available test distinguishes them
perfectly. The test need not realize any specified values elsewhere.
-/
namespace Theory.BinaryDiscrimination
noncomputable section
open Set StateCount ModelOperations Reconstruction PairTables

/-- Exact attainment at the two endpoints of a binary test. -/
abbrev Attains {W : Type*} [AddCommGroup W] [Module ℝ W] (O : Operations W) :=
  OperationalProperties.Attainment O

/-- Compactness of just the two probability readings suffices. -/
theorem of_compact {W : Type*} [AddCommGroup W] [Module ℝ W] (O : Operations W)
    (compact : ∀ x ∈ O.states, ∀ y ∈ O.states,
      IsCompact ((fun e : Module.Dual ℝ W => (e x, e y)) '' O.effects)) :
    Attains O := by
  intro x hx y hy approx
  let K := (fun e : Module.Dual ℝ W => (e x, e y)) '' O.effects
  obtain ⟨f,hf,_⟩ := approx 1 one_pos
  obtain ⟨_,⟨g,hg,rfl⟩,best⟩ := (compact x hx y hy).exists_isMaxOn
    (show K.Nonempty from ⟨_,mem_image_of_mem _ hf⟩)
    (continuous_snd.sub continuous_fst).continuousOn
  have sharp : 1 ≤ g y - g x := by
    by_contra! lt
    obtain ⟨e,he,hx',hy'⟩ := approx ((1-(g y-g x))/2) (by linarith)
    have : e y - e x ≤ g y - g x := best (mem_image_of_mem _ he)
    linarith
  have gx := (O.valid _ hg hx).1
  have gy := (O.valid _ hg hy).2
  exact ⟨g,hg,by linarith,by linarith⟩
end
end Theory.BinaryDiscrimination
