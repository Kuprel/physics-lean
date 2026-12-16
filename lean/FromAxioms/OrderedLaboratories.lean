import FromAxioms.WeightedTables
import FromAxioms.BitFaces
import FromAxioms.PartOnePremises

/-!
# Weighted preparations, exact tests and the selected omitted outcome

The two orderings use one apparatus. In particular there is no second
joint-readout premise for the transpose of an already available table.
-/
namespace FromAxioms.OrderedLaboratories
noncomputable section
open Set StateFromTests ModelOperations WeightedTables

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

structure Weighted (K : Set V) (w : Module.Dual ℝ V) : Prop where
  empty : (0 : V) ∈ cone K
  add : ∀ x ∈ cone K, ∀ y ∈ cone K, x + y ∈ cone K
  mul : ∀ x ∈ cone K, ∀ a : ℝ, 0 ≤ a → a • x ∈ cone K
  strict : ∀ x ∈ cone K, x ≠ 0 → 0 < w x
  unit : ∀ x, x ∈ cone K ∧ w x = 1 ↔ x ∈ K

variable {S B J T U : Type*} (E : Experiment S B J T U)
  (O : Operations (Joint T U)) (same : O.states = range (data E))

theorem local_weight (P : S → T → ℝ) (x : Local T) :
    x ∈ cone (range (row ∘ P)) ∧ x none = 1 ↔ x ∈ range (row ∘ P) :=
  normalized (LinearMap.proj none : Module.Dual ℝ (Local T))
    (by rintro _ ⟨s,rfl⟩; rfl)

theorem local_test (P : S → T → ℝ) (valid : ∀ s i, P s i ∈ Icc (0:ℝ) 1)
    {x : Local T} (hx : x ∈ cone (range (row ∘ P))) (e : T) :
    x (some e) ∈ Icc (0:ℝ) (x none) := by
  obtain ⟨r,hr,_,⟨s,rfl⟩,rfl⟩ := hx
  change r * P s e ∈ Icc (0:ℝ) (r * 1)
  exact ⟨mul_nonneg hr (valid s e).1,mul_le_mul_of_nonneg_left (valid s e).2 hr⟩

include same in
theorem weights [Nonempty S] [Nonempty B] (a1 : SourceNode.A1 O) (a4 : SourceNode.A4 E)
    (a5 : SourceNode.A5 E) :
    Weighted (range (data E)) total ∧
    Weighted (range (row ∘ E.read)) (LinearMap.proj none) ∧
    Weighted (range (row ∘ E.bit)) (LinearMap.proj none) := by
  obtain ⟨z,add,smul,pos⟩ := preparations E O same a1 a4
  obtain ⟨b,ba,bs,bp⟩ := local_cone E O same a1 a4 a5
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
        obtain ⟨p,hp,e,_⟩ := marginals E a4 s b hr
        exact ⟨p,hp,e⟩
    rw [← image]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨x+y,add _ hx _ hy,rfl⟩
  · intro x hx hn
    exact positive _ (by rintro _ ⟨s,rfl⟩; rfl) hx hn

include same in
theorem readout (e : T) (f : U) (a6 : SourceNode.A6 O (record e f))
    (b : Outcome → ℝ) (hb : ∀ i, b i = 0 ∨ b i = 1) :
    ∃ g ∈ O.effects, ∀ p ∈ cone (range (data E)),
      g p = ∑ i, b i * pair p (answer e i.1) (answer f i.2) ∧
      g p = ∑ i : Outcome, b i.swap * pair (WeightedTables.flip p) (answer f i.1) (answer e i.2) := by
  obtain ⟨g,hg,eq⟩ := grouped E O same e f a6 b hb
  refine ⟨g,hg,fun p hp => ⟨eq p hp,?_⟩⟩
  rw [eq p hp]
  exact Fintype.sum_equiv (Equiv.prodComm Bool Bool) _ _ fun i => by simp [flip_pair]

/-- Every entry has a bilinear value independent of how the two
local tests are represented. The four entries sum to the weight. -/
theorem probabilities (a5 : SourceNode.A5 E) (rev : SourceNode.A5 (swap E))
    {p : Joint T U} (hp : p ∈ cone (range (data E))) (e : T) (f : U) :
    (∀ i j a b, SameTest E.read a (answer e i) → SameTest E.bit b (answer f j) →
      pair p a b = cell e f (i,j) p ∧ 0 ≤ pair p a b) ∧
    (∑ i : Outcome, pair p (answer e i.1) (answer f i.2)) = total p := by
  constructor
  · intro i j a b ha hb
    rw [congruent E a5 rev hp ha hb,bilinear]
    exact ⟨rfl,nonnegative E hp e f _⟩
  · simpa only [bilinear,Prod.mk.eta] using exhaustive p e f

include same in
/-- The assumptions on the apparatus refer to the actual normalized
tables. No cone, conditional linear extension or bilinear probabilities
are supplied as inputs. -/
theorem weighted_laboratories [Nonempty S] [Nonempty B]
    (a1 : SourceNode.A1 O) (a4 : SourceNode.A4 E)
    (a5 : SourceNode.A5 E) (rev : SourceNode.A5 (swap E))
    (a6 : ∀ e f, SourceNode.A6 O (record e f)) :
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
  obtain ⟨j,l,r⟩ := weights E O same a1 a4 a5
  exact ⟨j,l,r,fun s b _ hr => marginals E a4 s b hr,
    fun _ hp => condition E a5 hp,fun _ hp => other_condition E rev hp,
    fun _ hp => probabilities E a5 rev hp,fun e f => readout E O same e f (a6 e f)⟩

section Tests
open BitTestLimits
variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [AddCommGroup W] [Module ℝ W]
  (R : Operations W) (C : W →ₗ[ℝ] ℝ × X) (K : Set X)

/-- Read a measurement by evaluating the actual effect at every
preparation in its calibrated coordinates. -/
def measured : Set ((X →L[ℝ] ℝ) × ℝ) :=
  {m | ∃ f ∈ R.effects, ∀ x ∈ R.states, f x = m.1 (C x).2 + m.2}

theorem exact_bit_tests (a12 : SourceNode.A12 R) (closed : ClosedTests R)
    (cal : C '' R.states = (fun v => ((1:ℝ),v)) '' K) :
    PartOnePremises.AllMeasurements K (measured R C) := by
  intro g b valid
  let e : X →ᵃ[ℝ] ℝ := g.toLinearMap.toAffineMap + AffineMap.const ℝ X b
  refine ⟨homogenize C e,(affine R a12 closed C K cal e valid).1,?_⟩
  intro x hx
  obtain ⟨v,_,eq⟩ := cal.subset (mem_image_of_mem C hx)
  rw [evaluate C e eq.symm,← eq]
  rfl

/-- A one-level omission for each relevant complement suffices.
The single A15 instance for another test cannot be substituted. -/
theorem single_level_face (L : Operations V) (single : L.states.Subsingleton)
    (e : Module.Dual ℝ W) (p : Module.Dual ℝ W) (j : V →ₗ[ℝ] W)
    (face : SourceNode.A15 L R p j) (compl : ∀ x ∈ R.states, p x = 1 - e x) :
    {x ∈ R.states | e x = 1}.Subsingleton := by
  intro y hy z hz
  have eq := BitFaces.unique_of_omission L R p e j face single compl hy.1 hy.2
  exact (Set.mem_singleton_iff.mp (eq ▸ hz : z ∈ ({y} : Set W))).symm

open BitFaces in
theorem other_test :
    SourceNode.A15 one bit omitTest corner ∧
    ∃ e ∈ bit.effects, (∃ x ∈ bit.states, e x = 0) ∧
      ¬ {x ∈ bit.states | e x = 1}.Subsingleton := by
  obtain ⟨e,he,h0,y,hy,z,hz,ey,ez,ne⟩ := edge
  exact ⟨omission,e,he,h0,fun h => ne (h ⟨hy,ey⟩ ⟨hz,ez⟩)⟩

end Tests
end
end FromAxioms.OrderedLaboratories
