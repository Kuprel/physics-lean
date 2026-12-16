import FromAxioms.BitTestLimits
import FromAxioms.WeightedTables

/-!
# Which probability-one faces does A15 determine?

A15 fixes the zero face of the specified omitted outcome. This gives
a unique sure-yes state for its complement if the embedded system has
one state. A square with a distinguished corner illustrates why that
conclusion does not extend to arbitrary tests just by using the same
embedding. This example satisfies the former sectorwise rule.
It makes no claim about A11 or a register representation.
-/
namespace FromAxioms.BitFaces
noncomputable section
open Set SourceNode ModelOperations StateFromTests

theorem unique_of_omission {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (L : Operations V) (R : Operations W)
    (p e : Module.Dual ℝ W) (j : V →ₗ[ℝ] W) (face : A15 L R p j)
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

abbrev Plane := Fin 2 → ℝ
abbrev W := ℝ × Plane
def square := Icc (0 : Plane) 1

/-- Complete binary tests and only the identity control. -/
def full {V : Type*} [AddCommGroup V] [Module ℝ V] (K : Set V) : Operations V where
  states := K
  changes := ⊥
  effects := {f | MapsTo f K (Icc (0:ℝ) 1)}
  onto := by
    intro f hf
    rw [Submonoid.mem_bot] at hf
    subst f
    exact image_id _
  valid := fun _ h => h

def bit := full (({1} : Set ℝ) ×ˢ square)
def one := full ({1} : Set ℝ)

def test (i : Fin 2) : Module.Dual ℝ W :=
  (LinearMap.proj i : Module.Dual ℝ Plane).comp (LinearMap.snd ℝ ℝ Plane)

def omitTest : Module.Dual ℝ W := (1/2:ℝ) • (test 0 + test 1)
def corner : ℝ →ₗ[ℝ] W := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prod 0

theorem test_valid (i : Fin 2) : test i ∈ bit.effects :=
  fun _ hx => ⟨hx.2.1 i,hx.2.2 i⟩

theorem omit_valid : omitTest ∈ bit.effects := by
  intro x hx
  change 1/2 * (x.2 0 + x.2 1) ∈ Icc (0:ℝ) 1
  have h (i) : x.2 i ∈ Icc (0:ℝ) 1 := ⟨hx.2.1 i,hx.2.2 i⟩
  constructor <;> linarith [(h 0).1,(h 0).2,(h 1).1,(h 1).2]

theorem omission : A15 one bit omitTest corner := by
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

theorem restrictions : A16 one bit corner ∧ A17 one bit corner ∧ A18 one bit corner := by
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

theorem edge :
    ∃ e ∈ bit.effects, (∃ x ∈ bit.states, e x = 0) ∧
      ∃ y ∈ bit.states, ∃ z ∈ bit.states, e y = 1 ∧ e z = 1 ∧ y ≠ z := by
  refine ⟨test 0,test_valid 0,⟨(1,0),⟨rfl,le_rfl,zero_le_one⟩,rfl⟩,
    (1,1),⟨rfl,zero_le_one,le_rfl⟩,(1,![1,0]),⟨rfl,?_,?_⟩,rfl,rfl,?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num
  · intro h
    exact one_ne_zero (congrArg (fun x : W => x.2 1) h)

def observe : Experiment Unit square square Unit (Fin 2) where
  left := fun _ => ()
  right := id
  read := fun _ _ => 1
  bit b := b.val
  both z _ := z.val
  probLeft := fun _ _ => ⟨zero_le_one,le_rfl⟩
  probBit := fun b i => ⟨b.property.1 i,b.property.2 i⟩
  yes := fun b _ i => ⟨b.property.1 i,b.property.2 i⟩
  no := fun _ _ _ => by simp

theorem experiment : SourceNode.A4 observe ∧ SourceNode.A5 observe ∧
    SourceNode.A4 (WeightedTables.swap observe) ∧ SourceNode.A5 (WeightedTables.swap observe) ∧
    SourceNode.A7 observe id ∧ SourceNode.A8 observe id ∧ SourceNode.A9 observe := by
  have indep : SourceNode.A4 observe := fun _ b => ⟨b,rfl,rfl⟩
  refine ⟨indep,?_,WeightedTables.independent_swap _ indep,?_,Subtype.val_injective,?_,?_⟩
  · intro z e
    exact ⟨fun _ => ⟨z,fun f => (one_mul _).symm⟩,fun h => False.elim (lt_irrefl _ h)⟩
  · intro z e
    refine ⟨fun _ => ⟨(),fun _ => (mul_one _).symm⟩,fun _ => ⟨(),fun _ => (mul_one _).symm⟩⟩
  · change IsSeqClosed (range (Subtype.val : square → Plane))
    rw [Subtype.range_coe]
    exact isClosed_Icc.isSeqClosed
  · exact fun _ _ _ h _ => Subtype.ext h

def controls : Unit →* (W →L[ℝ] W) := 1

theorem sources : A1 bit ∧ A2 (bit.changes : Set (Module.End ℝ W)) ∧ A3 bit ∧
    A10 controls ∧ Sectorwise controls bit.states id ∧ A12 bit ∧ BitTestLimits.ClosedTests bit := by
  have h12 : A12 bit := BitTestLimits.a12_of_complete bit (fun _ h => h)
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

def binary (e : Module.Dual ℝ W) : W →ₗ[ℝ] Matrix Bool Bool ℂ :=
  (Matrix.diagonalLinearMap Bool ℝ ℂ).comp (LinearMap.pi fun i =>
    (Algebra.linearMap ℝ ℂ).comp (if i then e else LinearMap.fst ℝ ℝ Plane - e))

theorem readout (e : Module.Dual ℝ W) (he : e ∈ bit.effects) : A6 bit (binary e) := by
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
end FromAxioms.BitFaces
