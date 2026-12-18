import math.WeightedTables
import physics.BitGeometry

namespace Theory.WeightedTables
noncomputable section
open Set StateFromTests ModelOperations

variable {S B J T U : Type*} (E : Experiment S B J T U)

theorem tomography (h9 : Axioms.A11 E) : Function.Injective (data E) := by
  intro z w e
  apply h9 z w
  · exact funext fun i => congrFun (congrFun e (some i)) none
  · exact funext fun j => congrFun (congrFun e none) (some j)
  · exact funext fun i => funext fun j => congrFun (congrFun e (some i)) (some j)

theorem marginals (h4 : Axioms.A9 E) (s : S) (b : B) {r : ℝ} (hr : 0 ≤ r) :
    ∃ p ∈ cone (range (data E)), left p = r • row (E.read s) ∧
      right p = r • row (E.bit b) ∧ total p = r := by
  obtain ⟨z,rfl,rfl⟩ := h4 s b
  refine ⟨r • data E z,⟨r,hr,_,mem_range_self _,rfl⟩,?_,rfl,?_⟩
  · funext i
    cases i <;> rfl
  · exact mul_one r

/-- A1 on the same normalized joint tables yields the cone operations.
A9 suffices to witness zero whenever both laboratories are populated. -/
theorem preparations [Nonempty S] [Nonempty B] (O : Operations (Joint T U))
    (same : O.states = range (data E)) (h1 : Axioms.A1 O) (h4 : Axioms.A9 E) :
    let K := cone (range (data E))
    (0 : Joint T U) ∈ K ∧ (∀ x ∈ K, ∀ y ∈ K, x+y ∈ K) ∧
    (∀ x ∈ K, ∀ a : ℝ, 0 ≤ a → a • x ∈ K) ∧
    ∀ x ∈ K, x ≠ 0 → 0 < total x := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨z,_⟩ := h4 s b
  have cv : Convex ℝ (range (data E)) := same ▸ (show Convex ℝ O.states from h1)
  exact ⟨zero ⟨_,mem_range_self z⟩,fun _ hx _ hy => plus cv hx hy,fun _ hx _ ha => scale hx ha,
    fun _ hx hn => positive total (by rintro _ ⟨i,rfl⟩; rfl) hx hn⟩

/-- Both conditional slices are weighted preparations, including the
null events to which ConditionalStates imposes no conditional-state assignment. -/
theorem condition (h5 : Axioms.ConditionalStates E) {p : Joint T U}
    (hp : p ∈ cone (range (data E))) (e : T) :
    p (some e) ∈ cone (range (row ∘ E.bit)) ∧
    p none - p (some e) ∈ cone (range (row ∘ E.bit)) := by
  obtain ⟨r,hr,_,⟨z,rfl⟩,rfl⟩ := hp
  have hs : data E z (some e) ∈ cone (range (row ∘ E.bit)) := by
    rcases (E.probLeft (E.left z) e).1.eq_or_lt with h|h
    · refine ⟨0,le_rfl,_,mem_range_self (E.right z),?_⟩
      rw [zero_smul]
      funext i
      cases i with
      | none => exact h.symm
      | some f => exact ((E.yes z e f).2.trans_eq h.symm).antisymm (E.yes z e f).1
    · obtain ⟨b,hb⟩ := (h5 z e).1 h
      refine ⟨_,h.le,_,mem_range_self b,?_⟩
      funext i
      cases i with
      | none => exact (mul_one _).symm
      | some f => exact hb f
  have hn : data E z none - data E z (some e) ∈ cone (range (row ∘ E.bit)) := by
    rcases (E.probLeft (E.left z) e).2.eq_or_lt with h|h
    · refine ⟨0,le_rfl,_,mem_range_self (E.right z),?_⟩
      rw [zero_smul]
      funext i
      cases i with
      | none => exact sub_eq_zero.mpr h.symm
      | some f =>
        exact ((E.no z e f).2.trans_eq (sub_eq_zero.mpr h.symm)).antisymm (E.no z e f).1
    · obtain ⟨b,hb⟩ := (h5 z e).2 h
      refine ⟨_,sub_nonneg.mpr h.le,_,mem_range_self b,?_⟩
      funext i
      cases i with
      | none => exact (mul_one _).symm
      | some f => exact hb f
  refine ⟨scale hs hr,?_⟩
  change r • data E z none - r • data E z (some e) ∈ _
  rw [← smul_sub]
  exact scale hn hr

theorem other_condition (h5 : Axioms.ConditionalStates (swap E)) {p : Joint T U}
    (hp : p ∈ cone (range (data E))) (f : U) :
    (fun i => p i (some f)) ∈ cone (range (row ∘ E.read)) ∧
    left p - (fun i => p i (some f)) ∈ cone (range (row ∘ E.read)) :=
  condition (swap E) h5 (flipped E hp) f

/-- Apply A3 to the actual readout once. Linearity extends the same
physical test to arbitrary weights. -/
theorem grouped (O : Operations (Joint T U)) (same : O.states = range (data E))
    (e : T) (f : U) (a3 : Axioms.A3 O (record e f))
    (b : Outcome → ℝ) (hb : ∀ i, b i = 0 ∨ b i = 1) :
    ∃ g ∈ O.effects, ∀ p ∈ cone (range (data E)),
      g p = ∑ i, b i * pair p (answer e i.1) (answer f i.2) := by
  obtain ⟨g,hg,eq⟩ := a3 b hb
  refine ⟨g,hg,?_⟩
  rintro _ ⟨r,_,x,hx,rfl⟩
  rw [map_smul,smul_eq_mul,eq x (same.symm ▸ hx),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [diagonal,bilinear,map_smul,smul_eq_mul]
  ring

/-- Every marginal and every yes slice is an actual weighted preparation. -/
theorem slice (h5 : Axioms.ConditionalStates E) {p : Joint T U} (hp : p ∈ cone (range (data E)))
    (i : Option T) : p i ∈ cone (range (row ∘ E.bit)) := by
  cases i with
  | some e => exact (condition E h5 hp e).1
  | none =>
    obtain ⟨r,hr,_,⟨z,rfl⟩,rfl⟩ := hp
    exact ⟨r,hr,_,mem_range_self (E.right z),rfl⟩

/-- The local cones are exactly the projections of the joint cone. -/
theorem local_image [Nonempty S] (h4 : Axioms.A9 E) (h5 : Axioms.ConditionalStates E) :
    right '' cone (range (data E)) = cone (range (row ∘ E.bit)) := by
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact slice E h5 hp none
  · rintro ⟨r,hr,_,⟨b,rfl⟩,rfl⟩
    obtain ⟨s⟩ := ‹Nonempty S›
    obtain ⟨p,hp,_,h,_⟩ := marginals E h4 s b hr
    exact ⟨p,hp,h⟩

theorem right_congr (h5 : Axioms.ConditionalStates E) {p : Joint T U} (hp : p ∈ cone (range (data E)))
    (a : Option T →₀ ℝ) {b c : Option U →₀ ℝ} (eq : SameTest E.bit b c) :
    pair p a b = pair p a c := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add i j hi hj => simp only [map_add,LinearMap.add_apply,hi,hj]
  | single i r =>
    obtain ⟨s,_,_,⟨x,rfl⟩,hx⟩ := slice E h5 hp i
    have hs : Finsupp.linearCombination ℝ (p i) =
        s • Finsupp.linearCombination ℝ (row (E.bit x)) := by
      ext j
      simp [Finsupp.linearCombination_single,hx]
    simp only [pair,Finsupp.linearCombination_single,LinearMap.smul_apply,hs,eq x]

/-- Joint probabilities depend only on the two local probability rules.
Thus the pairing descends from formal sums to operational tests. -/
theorem congruent (h5 : Axioms.ConditionalStates E) (rev : Axioms.ConditionalStates (swap E))
    {p : Joint T U} (hp : p ∈ cone (range (data E)))
    {a c : Option T →₀ ℝ} {b d : Option U →₀ ℝ}
    (ha : SameTest E.read a c) (hb : SameTest E.bit b d) :
    pair p a b = pair p c d := by
  rw [right_congr E h5 hp a hb, ← flip_pair, ← flip_pair p c d]
  exact right_congr (swap E) rev (flipped E hp) d ha

theorem independent_swap (h4 : Axioms.A9 E) : Axioms.A9 (swap E) := by
  intro b s
  obtain ⟨z,hs,hb⟩ := h4 s b
  exact ⟨z,hb,hs⟩

/-- The local cones are additive as well, since the same marginal map
takes an unrecorded mixture to the mixture of its marginals. -/
theorem local_cone [Nonempty S] [Nonempty B] (O : Operations (Joint T U))
    (same : O.states = range (data E)) (h1 : Axioms.A1 O) (h4 : Axioms.A9 E)
    (h5 : Axioms.ConditionalStates E) :
    let K := cone (range (row ∘ E.bit))
    (0 : Local U) ∈ K ∧ (∀ x ∈ K, ∀ y ∈ K, x+y ∈ K) ∧
    (∀ x ∈ K, ∀ a : ℝ, 0 ≤ a → a • x ∈ K) ∧
    ∀ x ∈ K, x ≠ 0 → 0 < x none := by
  refine ⟨zero (range_nonempty _),?_,fun _ hx _ ha => scale hx ha,?_⟩
  · intro x hx y hy
    rw [← local_image E h4 h5] at hx hy ⊢
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    exact ⟨a+b,(preparations E O same h1 h4).2.1 _ ha _ hb,rfl⟩
  · intro x hx hn
    exact positive (LinearMap.proj none : Module.Dual ℝ (Local U))
      (by rintro _ ⟨b,rfl⟩; rfl) hx hn
end
end Theory.WeightedTables
