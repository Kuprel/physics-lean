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

/-- In a convex set, sharp discrimination on available tests is equivalent
to the same property for every bounded linear rule. Separate the midpoint
of a putative face from a zero and use the upper bound at both ends. -/
theorem singleton_iff {W : Type*} [AddCommGroup W] [Module ℝ W] (O : Operations W)
    (mix : Convex ℝ O.states) (approx : OperationalProperties.Approximation O)
    (attain : Attains O) :
    (∀ g ∈ O.effects, (∃ z ∈ O.states, g z = 0) → {x ∈ O.states | g x = 1}.Subsingleton) ↔
    ∀ e : Module.Dual ℝ W, MapsTo e O.states (Icc 0 1) →
      (∃ z ∈ O.states, e z = 0) → {x ∈ O.states | e x = 1}.Subsingleton := by
  constructor
  · rintro single e valid ⟨z,hz,ez⟩ x ⟨hx,ex⟩ y ⟨hy,ey⟩
    let m := (1/2:ℝ) • x + (1/2:ℝ) • y
    have hm : m ∈ O.states := mix hx hy (by norm_num) (by norm_num) (by norm_num)
    have em : e m = 1 := by norm_num [m,ex,ey]
    obtain ⟨g,hg,gz,gm⟩ := approx.distinguish attain valid hz hm ez em
    have gx := (O.valid g hg hx).2
    have gy := (O.valid g hg hy).2
    simp only [m,map_add,map_smul,smul_eq_mul] at gm
    exact single g hg ⟨z,hz,gz⟩ ⟨hx,by linarith⟩ ⟨hy,by linarith⟩
  · exact fun single g hg => single g (O.valid g hg)
end
end Theory.BinaryDiscrimination
