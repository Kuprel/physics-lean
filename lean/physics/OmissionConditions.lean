import math.OmissionExamples
import physics.Axioms

/-!
# What a single omission requires

With equal finite state counts, exact image forces injectivity. With
all bounded effects, mapping states into states gives restriction of
tests. Without those additional hypotheses, each of A15 through A19
can fail while the other four hold.
-/
namespace Theory.Axioms
open Set ModelOperations OperationModels
noncomputable section

section Criteria
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {L : Operations V} {R : Operations W} {p : Module.Dual ℝ W} {j : V →ₗ[ℝ] W}

theorem A16.injective_iff (face : A16 L R p j) (fin : L.states.Finite) :
    A15 L j ↔ {v ∈ R.states | p v = 0}.ncard = L.states.ncard := by
  rw [← face]
  exact (ncard_image_iff fin).symm

theorem A17.of_full (full : Full L) (into : MapsTo j L.states R.states) :
    A17 L R j := fun f hf => ⟨f.comp j,full _ ((R.valid f hf).comp into),fun _ _ => rfl⟩

theorem A16.restrict_tests (face : A16 L R p j) (full : Full L) :
    A17 L R j :=
  A17.of_full full fun _ hx => (face.subset (mem_image_of_mem _ hx)).1

end Criteria

section Independence
open OmissionExamples

inductive OmissionLaw
  | faithful | image | tests | extend | restrict

def OmissionLaw.holds (L R : Operations Space) (j : Module.End ℝ Space) : OmissionLaw → Prop
  | .faithful => A15 L j
  | .image => A16 L R last j
  | .tests => A17 L R j
  | .extend => A18 L R j
  | .restrict => A19 L R j

private theorem rigid_extension {S : Set Space} {full : Bool} (R : Operations Space)
    (j : Module.End ℝ Space) : A18 (lab S full false) R j := by
  intro g hg
  have : g = 1 := hg
  subst g
  exact ⟨1,R.changes.one_mem,fun _ _ => rfl⟩

private theorem rigid_restriction (L : Operations Space) (j : Module.End ℝ Space) :
    A19 L (lab three true false) j := by
  intro f hf _
  have : f = 1 := hf
  subst f
  exact ⟨1,L.changes.one_mem,fun _ _ => rfl⟩

private theorem pair_image (full small big : Bool) :
    A16 (lab two full small) (lab three true big) last LinearMap.id := by
  change id '' two = {v ∈ three | last v = 0}
  rw [image_id,face]

private theorem tests_missing : ¬ A17 (lab two false false) (lab three true false) LinearMap.id := by
  intro h
  obtain ⟨e,he,read⟩ := h first (first_available false)
  have hx : x ∈ two := by simp [two]
  have hy : y ∈ two := by simp [two]
  have same := he.2.resolve_left (by decide)
  exact one_ne_zero ((read x hx).trans ((same x hx y hy).trans (read y hy).symm))

private theorem extension_missing : ¬ A18 (lab two true true) (lab three true false) LinearMap.id := by
  intro h
  obtain ⟨f,hf,read⟩ := h exchange exchanged
  have : f = 1 := hf
  subst f
  exact distinct (read x (by change x ∈ two; simp [two]))

private theorem restriction_missing : ¬ A19 (lab two true false) (lab three true true) LinearMap.id := by
  intro h
  have fixed : ⇑exchange '' (id '' two) = id '' two := by rw [image_id,exchanged]
  obtain ⟨g,hg,read⟩ := h exchange exchanged_three fixed
  have : g = 1 := hg
  subst g
  exact distinct (read x (by change x ∈ two; simp [two])).symm

/-- Keep the same three large preparations and the same witnessed
omitted outcome throughout. The two small labels x and y are always
present. This tests one inclusion, not the finite-chain version of A19. -/
theorem independent_omission_laws (omitLaw : OmissionLaw) :
    ∃ (L R : Operations Space) (j : Module.End ℝ Space),
      two ⊆ L.states ∧ R.states = three ∧ last ∈ R.effects ∧
      (∃ u ∈ R.states, last u = 1) ∧
      ∀ law, OmissionLaw.holds L R j law ↔ law ≠ omitLaw := by
  have idFaithful (S : Set Space) (full move : Bool) : A15 (lab S full move) LinearMap.id :=
    fun _ _ _ _ eq => eq
  have witness (move : Bool) : ∃ u ∈ (lab three true move).states, last u = 1 :=
    ⟨z,mem_insert _ _,rfl⟩
  have image : A16 (lab three true false) (lab three true false) last merge :=
    merged.trans face.symm
  have notFaithful : ¬ A15 (lab three true false) merge := by
    intro h
    have same := h (x₁ := z) (x₂ := x) (mem_insert _ _) (two_subset (by simp [two]))
      (by simp [merge,z,x])
    exact one_ne_zero (congrArg last same)
  have notImage : ¬ A16 (lab three true false) (lab three true false) last LinearMap.id := by
    intro h
    exact one_ne_zero (h.subset (mem_image_of_mem _ (show z ∈ three from mem_insert _ _))).2
  have idTests : A17 (lab three true false) (lab three true false) LinearMap.id :=
    A17.of_full (full_tests _ _) (fun _ h => h)
  have mergedTests := image.restrict_tests (full_tests _ _)
  have extendedTests := (pair_image true true false).restrict_tests (full_tests _ _)
  have restrictedTests := (pair_image true false true).restrict_tests (full_tests _ _)
  cases omitLaw
  case' faithful => refine ⟨lab three true false,lab three true false,merge,two_subset,
    rfl,last_available _,witness _,?_⟩
  case' image => refine ⟨lab three true false,lab three true false,LinearMap.id,two_subset,
    rfl,last_available _,witness _,?_⟩
  case' tests => refine ⟨lab two false false,lab three true false,LinearMap.id,Subset.rfl,
    rfl,last_available _,witness _,?_⟩
  case' extend => refine ⟨lab two true true,lab three true false,LinearMap.id,Subset.rfl,
    rfl,last_available _,witness _,?_⟩
  case' restrict => refine ⟨lab two true false,lab three true true,LinearMap.id,Subset.rfl,
    rfl,last_available _,witness _,?_⟩
  all_goals
    intro law
    cases law <;> simp [OmissionLaw.holds] <;>
      first | assumption | apply idFaithful | apply pair_image | apply rigid_extension |
        apply rigid_restriction | exact tests_missing | exact extension_missing | exact restriction_missing
end Independence

end
end Theory.Axioms
