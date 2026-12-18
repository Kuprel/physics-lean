import math.BitFaces
import physics.BitTestLimits
import physics.WeightedTables

open Theory.OperationalProperties

namespace Theory.BitFaces
noncomputable section
open Set Axioms ModelOperations StateFromTests

theorem unique_of_omission {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (L : Operations V) (R : Operations W)
    (p e : Module.Dual ℝ W) (j : V →ₗ[ℝ] W) (face : OmissionFace L R p j)
    (single : L.states.Subsingleton) (complement : ∀ x ∈ R.states, p x = 1 - e x)
    {y : W} (hy : y ∈ R.states) (yes : e y = 1) :
    {x ∈ R.states | e x = 1} = {y} := by
  have eq : {x ∈ R.states | e x = 1} = ⇑j '' L.states := by
    rw [face.2]
    ext x
    refine and_congr_right fun hx => ?_
    rw [complement x hx,sub_eq_zero,eq_comm]
  refine Set.Subsingleton.eq_singleton_of_mem ?_ (show y ∈ {x ∈ R.states | e x = 1} from ⟨hy,yes⟩)
  rw [eq]
  exact single.image _

theorem omission : OmissionFace one bit omitTest corner := by
  refine ⟨subsingleton_singleton.injOn _,?_⟩
  change corner '' ({1} : Set ℝ) = _
  rw [image_singleton]
  ext x
  constructor
  · rintro rfl
    exact ⟨⟨rfl,le_rfl,zero_le_one⟩,by simp [omitTest,test,corner]⟩
  · rintro ⟨hx,h⟩
    change 1/2 * (x.2 0 + x.2 1) = 0 at h
    have nn (i) : 0 ≤ x.2 i := hx.2.1 i
    apply mem_singleton_iff.mpr
    refine Prod.ext hx.1 ?_
    funext i
    change x.2 i = 0
    fin_cases i <;> norm_num <;> linarith [nn 0,nn 1]

theorem restrictions : A19 one bit corner ∧ A20 one bit corner ∧ A21 one bit corner := by
  refine ⟨?_,?_,?_⟩
  · intro e he
    refine ⟨e.comp corner,?_,fun _ _ => rfl⟩
    intro x hx
    exact bit.valid e he (omission.2.subset (mem_image_of_mem _ hx)).1
  · intro g hg
    have h : g = 1 := Submonoid.mem_bot.mp hg
    subst g
    exact ⟨1,bit.changes.one_mem,fun _ _ => rfl⟩
  · intro g hg _
    have h : g = 1 := Submonoid.mem_bot.mp hg
    subst g
    exact ⟨1,one.changes.one_mem,fun _ _ => rfl⟩

theorem experiment : Axioms.A9 observe ∧ Axioms.ConditionalStates observe ∧
    Axioms.A9 (WeightedTables.swap observe) ∧ Axioms.ConditionalStates (WeightedTables.swap observe) ∧
    Axioms.BitCoordinates observe id ∧ Axioms.A6 observe id ∧ Axioms.A11 observe := by
  have indep : Axioms.A9 observe := fun _ b => ⟨b,rfl,rfl⟩
  have two : Nontrivial square :=
    ⟨⟨⟨0,left_mem_Icc.mpr zero_le_one⟩,⟨1,right_mem_Icc.mpr zero_le_one⟩,
      fun h => (zero_ne_one : (0 : Plane) ≠ 1) (congrArg Subtype.val h)⟩⟩
  refine ⟨indep,?_,WeightedTables.independent_swap _ indep,?_,⟨Subtype.val_injective,two⟩,?_,?_⟩
  · intro z e
    exact ⟨fun _ => ⟨z,fun f => (one_mul _).symm⟩,fun h => False.elim (lt_irrefl _ h)⟩
  · intro z e
    refine ⟨fun _ => ⟨(),fun _ => (mul_one _).symm⟩,fun _ => ⟨(),fun _ => (mul_one _).symm⟩⟩
  · change IsSeqClosed (range (Subtype.val : square → Plane))
    rw [Subtype.range_coe]
    exact isClosed_Icc.isSeqClosed
  · exact fun _ _ _ h _ => Subtype.ext h

theorem sources : A1 bit ∧ ModelOperations.Sequential (bit.changes : Set (Module.End ℝ W)) ∧ A2 bit ∧
    ClosedControls controls ∧ Sectorwise controls bit.states id ∧ BitCompleteness bit ∧ BitTestLimits.ClosedTests bit := by
  have h12 : BitCompleteness bit := BitTestLimits.of_all_effects bit (fun _ h => h)
  refine ⟨(convex_singleton (1:ℝ)).prod (convex_Icc _ _),?_,?_,?_,?_,h12,
    (BitTestLimits.exact_iff bit h12.approx).mpr (fun _ h => h)⟩
  · exact fun _ hf _ hg => bit.changes.mul_mem hf hg
  · intro g hg f hf
    have eq : g = 1 := Submonoid.mem_bot.mp hg
    subst g
    exact hf
  · exact (Set.finite_range controls).isClosed
  · intro x _ y _ h
    exact ⟨_,Joined.refl _,h⟩

theorem readout (e : Module.Dual ℝ W) (he : e ∈ bit.effects) : A3 bit (binary e) := by
  intro p hp
  refine ⟨p true • e + p false • (LinearMap.fst ℝ ℝ Plane - e),?_,?_⟩
  · intro x hx
    obtain ⟨lo,hi⟩ := bit.valid _ he hx
    have h : x.1 = 1 := hx.1
    change p true * e x + p false * (x.1 - e x) ∈ Icc (0:ℝ) 1
    rcases hp true with ht|ht <;> rcases hp false with hf|hf <;>
      rw [ht,hf,h] <;> constructor <;> linarith
  · intro x _
    simp [binary,Matrix.diagonalLinearMap]
end
end Theory.BitFaces
