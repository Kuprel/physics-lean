import math.OrderedLaboratories
import physics.BitFaces
import math.FiniteCounts

namespace Theory.OrderedLaboratories
noncomputable section
open Set StateFromTests ModelOperations WeightedTables

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

variable {S B J T U : Type*} (E : Experiment S B J T U)
  (O : Operations (Joint T U)) (same : O.states = range (data E))

include same in
theorem weights [Nonempty S] [Nonempty B] (a1 : Axioms.A1 O) (a7 : Axioms.A9 E)
    (a8 : Axioms.ConditionalStates E) :
    Weighted (range (data E)) total ∧
    Weighted (range (row ∘ E.read)) (LinearMap.proj none) ∧
    Weighted (range (row ∘ E.bit)) (LinearMap.proj none) := by
  obtain ⟨z,add,smul,pos⟩ := preparations E O same a1 a7
  obtain ⟨b,ba,bs,bp⟩ := local_cone E O same a1 a7 a8
  refine ⟨⟨z,add,smul,pos,units E⟩,⟨zero (range_nonempty _),?_,
    fun _ hx _ ha => scale hx ha,?_,local_weight E.read⟩,⟨b,ba,bs,bp,local_weight E.bit⟩⟩
  · have image : left '' cone (range (data E)) = cone (range (row ∘ E.read)) := by
      ext x
      constructor
      · rintro ⟨_,⟨r,hr,_,⟨z,rfl⟩,rfl⟩,rfl⟩
        refine ⟨r,hr,_,mem_range_self (E.left z),?_⟩
        funext i
        cases i <;> rfl
      · rintro ⟨r,hr,_,⟨s,rfl⟩,rfl⟩
        obtain ⟨b⟩ := ‹Nonempty B›
        obtain ⟨p,hp,e,_⟩ := marginals E a7 s b hr
        exact ⟨p,hp,e⟩
    rw [← image]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨x+y,add _ hx _ hy,rfl⟩
  · intro x hx hn
    exact positive _ (by rintro _ ⟨s,rfl⟩; rfl) hx hn

include same in
theorem readout (e : T) (f : U) (a3 : Axioms.A3 O (record e f))
    (b : Outcome → ℝ) (hb : ∀ i, b i = 0 ∨ b i = 1) :
    ∃ g ∈ O.effects, ∀ p ∈ cone (range (data E)),
      g p = ∑ i, b i * pair p (answer e i.1) (answer f i.2) ∧
      g p = ∑ i : Outcome, b i.swap * pair (WeightedTables.flip p) (answer f i.1) (answer e i.2) := by
  obtain ⟨g,hg,eq⟩ := grouped E O same e f a3 b hb
  refine ⟨g,hg,fun p hp => ⟨eq p hp,?_⟩⟩
  rw [eq p hp]
  exact Fintype.sum_equiv (Equiv.prodComm Bool Bool) _ _ fun i => by simp [flip_pair]

/-- Every entry has a bilinear value independent of how the two
local tests are represented. The four entries sum to the weight. -/
theorem probabilities (a8 : Axioms.ConditionalStates E) (rev : Axioms.ConditionalStates (swap E))
    {p : Joint T U} (hp : p ∈ cone (range (data E))) (e : T) (f : U) :
    (∀ i j a b, SameTest E.read a (answer e i) → SameTest E.bit b (answer f j) →
      pair p a b = cell e f (i,j) p ∧ 0 ≤ pair p a b) ∧
    (∑ i : Outcome, pair p (answer e i.1) (answer f i.2)) = total p := by
  constructor
  · intro i j a b ha hb
    rw [congruent E a8 rev hp ha hb,bilinear]
    exact ⟨rfl,nonnegative E hp e f _⟩
  · simpa only [bilinear,Prod.mk.eta] using exhaustive p e f

include same in
/-- The assumptions on the apparatus refer to the actual normalized
tables. No cone, conditional linear extension or bilinear probabilities
are supplied as inputs. -/
theorem weighted_laboratories [Nonempty S] [Nonempty B]
    (a1 : Axioms.A1 O) (a7 : Axioms.A9 E)
    (a8 : Axioms.ConditionalStates E) (rev : Axioms.ConditionalStates (swap E))
    (a3 : ∀ e f, Axioms.A3 O (record e f)) :
    let K := cone (range (data E))
    Weighted (range (data E)) total ∧
    Weighted (range (row ∘ E.read)) (LinearMap.proj none) ∧
    Weighted (range (row ∘ E.bit)) (LinearMap.proj none) ∧
    (∀ s b (r : ℝ), 0 ≤ r → ∃ p ∈ K, left p = r • row (E.read s) ∧
      right p = r • row (E.bit b) ∧ total p = r) ∧
    (∀ p ∈ K, ∀ e : T, p (some e) ∈ cone (range (row ∘ E.bit)) ∧
      p none - p (some e) ∈ cone (range (row ∘ E.bit))) ∧
    (∀ p ∈ K, ∀ f : U, (fun i => p i (some f)) ∈ cone (range (row ∘ E.read)) ∧
      left p - (fun i => p i (some f)) ∈ cone (range (row ∘ E.read))) ∧
    (∀ p ∈ K, ∀ e f, (∀ i j a b, SameTest E.read a (answer e i) →
      SameTest E.bit b (answer f j) → pair p a b = cell e f (i,j) p ∧ 0 ≤ pair p a b) ∧
      (∑ i : Outcome, pair p (answer e i.1) (answer f i.2)) = total p) ∧
    (∀ e f (b : Outcome → ℝ), (∀ i, b i = 0 ∨ b i = 1) →
      ∃ g ∈ O.effects, ∀ p ∈ K,
        g p = ∑ i, b i * pair p (answer e i.1) (answer f i.2) ∧
        g p = ∑ i : Outcome, b i.swap * pair (WeightedTables.flip p)
          (answer f i.1) (answer e i.2)) := by
  obtain ⟨j,l,r⟩ := weights E O same a1 a7 a8
  exact ⟨j,l,r,fun s b _ hr => marginals E a7 s b hr,
    fun _ hp => condition E a8 hp,fun _ hp => other_condition E rev hp,
    fun _ hp => probabilities E a8 rev hp,fun e f => readout E O same e f (a3 e f)⟩

section Tests
open BitTestLimits
variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [AddCommGroup W] [Module ℝ W]
  (R : Operations W) (C : W →ₗ[ℝ] ℝ × X) (K : Set X)

theorem exact_bit_tests (a6 : Axioms.BitCompleteness R) (closed : ClosedTests R)
    (cal : C '' R.states = (fun v => ((1:ℝ),v)) '' K) :
    PartOnePremises.AllMeasurements K (measured R C) := by
  intro g b valid
  let e : X →ᵃ[ℝ] ℝ := g.toLinearMap.toAffineMap + AffineMap.const ℝ X b
  refine ⟨homogenize C e,(affine R a6 closed C K cal e valid).1,?_⟩
  intro x hx
  obtain ⟨v,_,eq⟩ := cal.subset (mem_image_of_mem C hx)
  rw [evaluate C e eq.symm,← eq]
  rfl

/-- A one-level omission for each relevant complement suffices.
The single OmissionFace instance for another test cannot be substituted. -/
theorem single_level_face (L : Operations V) (single : L.states.Subsingleton)
    (e : Module.Dual ℝ W) (p : Module.Dual ℝ W) (j : V →ₗ[ℝ] W)
    (face : Axioms.OmissionFace L R p j) (compl : ∀ x ∈ R.states, p x = 1 - e x) :
    {x ∈ R.states | e x = 1}.Subsingleton := by
  intro y hy z hz
  have eq := BitFaces.unique_of_omission L R p e j face single compl hy.1 hy.2
  exact (Set.mem_singleton_iff.mp (eq ▸ hz : z ∈ ({y} : Set W))).symm

open BitFaces in
theorem other_test :
    Axioms.OmissionFace one bit omitTest corner ∧
    ∃ e ∈ bit.effects, (∃ x ∈ bit.states, e x = 0) ∧
      ¬ {x ∈ bit.states | e x = 1}.Subsingleton := by
  obtain ⟨e,he,h0,y,hy,z,hz,ey,ez,ne⟩ := edge
  exact ⟨omission,e,he,h0,fun h => ne (h ⟨hy,ey⟩ ⟨hz,ez⟩)⟩
end Tests
end
end Theory.OrderedLaboratories
