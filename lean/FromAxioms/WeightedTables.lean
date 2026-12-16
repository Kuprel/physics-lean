import FromAxioms.BitGeometry

/-!
# The cone of weighted probability tables

Use an extra index for the certain test. Its value records the weight,
so a nonzero preparation determines both its weight and its normalized
table. No finite-dimensional hypothesis on distant laboratories is
needed for the cone or for bilinearity.
-/
namespace FromAxioms.WeightedTables
noncomputable section
open Set StateFromTests ModelOperations

section Cone
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
def cone (K : Set V) := {x | ∃ r : ℝ, 0 ≤ r ∧ ∃ y ∈ K, x = r • y}

theorem zero {K : Set V} (hne : K.Nonempty) : (0 : V) ∈ cone K := by
  obtain ⟨x,hx⟩ := hne
  exact ⟨0,le_rfl,x,hx,(zero_smul ℝ x).symm⟩

theorem scale {K : Set V} {x : V} (hx : x ∈ cone K) {t : ℝ} (ht : 0 ≤ t) :
    t • x ∈ cone K := by
  obtain ⟨r,hr,y,hy,rfl⟩ := hx
  exact ⟨t*r,mul_nonneg ht hr,y,hy,smul_smul _ _ _⟩

theorem plus {K : Set V} (hc : Convex ℝ K) {x y : V} (hx : x ∈ cone K)
    (hy : y ∈ cone K) : x+y ∈ cone K := by
  obtain ⟨a,ha,u,hu,rfl⟩ := hx
  obtain ⟨b,hb,v,hv,rfl⟩ := hy
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have ea : a = 0 := by linarith
    have eb : b = 0 := by linarith
    rw [ea,eb,zero_smul,zero_smul,add_zero]
    exact zero ⟨u,hu⟩
  refine ⟨a+b,h.le,_,hc hu hv (div_nonneg ha h.le) (div_nonneg hb h.le)
    (by rw [← add_div,div_self h.ne']),?_⟩
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ h.ne']

theorem normalized {K : Set V} (w : Module.Dual ℝ V) (hw : ∀ y ∈ K, w y = 1)
    {x : V} : x ∈ cone K ∧ w x = 1 ↔ x ∈ K := by
  constructor
  · rintro ⟨⟨t,_,y,hy,rfl⟩,e⟩
    rw [map_smul,smul_eq_mul,hw _ hy,mul_one] at e
    rwa [e,one_smul]
  · intro hx
    exact ⟨⟨1,zero_le_one,x,hx,(one_smul ℝ x).symm⟩,hw _ hx⟩

theorem positive {K : Set V} (w : Module.Dual ℝ V) (hw : ∀ y ∈ K, w y = 1)
    {x : V} (hx : x ∈ cone K) (hn : x ≠ 0) : 0 < w x := by
  obtain ⟨t,ht,y,hy,rfl⟩ := hx
  rw [map_smul,smul_eq_mul,hw _ hy,mul_one]
  exact ht.lt_of_ne' (by rintro rfl; exact hn (zero_smul _ _))

end Cone

variable {S B J T U : Type*} (E : Experiment S B J T U)

abbrev Local (I : Type*) := Option I → ℝ
abbrev Joint (T U : Type*) := Option T → Option U → ℝ

def row {I : Type*} (p : I → ℝ) : Local I
  | none => 1
  | some e => p e

def data (z : J) : Joint T U
  | none => row (E.bit (E.right z))
  | some e => fun
    | none => E.read (E.left z) e
    | some f => E.both z e f

def total : Module.Dual ℝ (Joint T U) :=
  (LinearMap.proj none : Module.Dual ℝ (Local U)).comp
    (LinearMap.proj none : Joint T U →ₗ[ℝ] Local U)

def event (i : Option T) : Option T →₀ ℝ := Finsupp.single i 1

/-- Tests extend by linearity on finite formal combinations of outcomes.
The table determines every pairing, including complements. -/
def pair (p : Joint T U) :
    (Option T →₀ ℝ) →ₗ[ℝ] Module.Dual ℝ (Option U →₀ ℝ) :=
  Finsupp.linearCombination ℝ (fun i => Finsupp.linearCombination ℝ (p i))

theorem entry (p : Joint T U) (i : Option T) (j : Option U) :
    pair p (event i) (event j) = p i j := by
  simp [pair,event,Finsupp.linearCombination_single]

theorem tomography (h9 : SourceNode.A9 E) : Function.Injective (data E) := by
  intro z w e
  apply h9 z w
  · exact funext fun i => congrFun (congrFun e (some i)) none
  · exact funext fun j => congrFun (congrFun e none) (some j)
  · exact funext fun i => funext fun j => congrFun (congrFun e (some i)) (some j)


def swap : Experiment B S J U T where
  left := E.right
  right := E.left
  read := E.bit
  bit := E.read
  both z f e := E.both z e f
  probLeft := E.probBit
  probBit := E.probLeft
  yes z f e := ⟨(E.yes z e f).1,sub_nonneg.mp (E.no z e f).1⟩
  no z f e := ⟨sub_nonneg.mpr (E.yes z e f).2,by linarith [(E.no z e f).2]⟩

theorem data_swap (z : J) (i : Option T) (j : Option U) :
    data (swap E) z j i = data E z i j := by cases i <;> cases j <;> rfl

def left (p : Joint T U) : Local T := fun i => p i none
def right (p : Joint T U) : Local U := p none

theorem marginals (h4 : SourceNode.A4 E) (s : S) (b : B) {r : ℝ} (hr : 0 ≤ r) :
    ∃ p ∈ cone (range (data E)), left p = r • row (E.read s) ∧
      right p = r • row (E.bit b) ∧ total p = r := by
  obtain ⟨z,rfl,rfl⟩ := h4 s b
  refine ⟨r • data E z,⟨r,hr,_,mem_range_self _,rfl⟩,?_,rfl,?_⟩
  · funext i
    cases i <;> rfl
  · exact mul_one r

theorem units (p : Joint T U) :
    p ∈ cone (range (data E)) ∧ total p = 1 ↔ p ∈ range (data E) :=
  normalized total (by rintro _ ⟨z,rfl⟩; rfl)

/-- A1 on the same normalized joint tables yields the cone operations.
A4 suffices to witness zero whenever both laboratories are populated. -/
theorem preparations [Nonempty S] [Nonempty B] (O : Operations (Joint T U))
    (same : O.states = range (data E)) (h1 : SourceNode.A1 O) (h4 : SourceNode.A4 E) :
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

theorem valid {p : Joint T U} (hp : p ∈ cone (range (data E))) (i : Option T) (j : Option U) :
    pair p (event i) (event j) ∈ Icc (0 : ℝ) (total p) := by
  obtain ⟨r,hr,_,⟨z,rfl⟩,rfl⟩ := hp
  rw [entry]
  have hj : data E z i j ∈ Icc (0 : ℝ) 1 := by
    cases i with
    | none =>
      cases j with
      | none => exact ⟨zero_le_one,le_rfl⟩
      | some f => exact E.probBit _ f
    | some e =>
      cases j with
      | none => exact E.probLeft _ e
      | some f => exact ⟨(E.yes z e f).1,(E.yes z e f).2.trans (E.probLeft _ e).2⟩
  exact ⟨mul_nonneg hr hj.1,mul_le_mul_of_nonneg_left hj.2 hr⟩

/-- Both conditional slices are weighted preparations, including the
null events to which A5 imposes no conditional-state assignment. -/
theorem condition (h5 : SourceNode.A5 E) {p : Joint T U}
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


/-- Both lab orders describe the transpose of exactly the same data. -/
def flip (p : Joint T U) : Joint U T := fun j i => p i j

theorem flipped {p : Joint T U} (hp : p ∈ cone (range (data E))) :
    flip p ∈ cone (range (data (swap E))) := by
  obtain ⟨r,hr,_,⟨z,rfl⟩,rfl⟩ := hp
  refine ⟨r,hr,_,mem_range_self z,?_⟩
  funext j i
  exact congrArg (r * ·) (data_swap E z i j).symm

theorem other_condition (h5 : SourceNode.A5 (swap E)) {p : Joint T U}
    (hp : p ∈ cone (range (data E))) (f : U) :
    (fun i => p i (some f)) ∈ cone (range (row ∘ E.read)) ∧
    left p - (fun i => p i (some f)) ∈ cone (range (row ∘ E.read)) :=
  condition (swap E) h5 (flipped E hp) f

def atTest (i : Option T) (j : Option U) : Module.Dual ℝ (Joint T U) :=
  (LinearMap.proj j : Module.Dual ℝ (Local U)).comp
    (LinearMap.proj i : Joint T U →ₗ[ℝ] Local U)

abbrev Outcome := Bool × Bool

def cell (e : T) (f : U) : Outcome → Module.Dual ℝ (Joint T U)
  | (true,true) => atTest (some e) (some f)
  | (true,false) => atTest (some e) none - atTest (some e) (some f)
  | (false,true) => atTest none (some f) - atTest (some e) (some f)
  | (false,false) => (total - atTest (some e) none) -
      (atTest none (some f) - atTest (some e) (some f))

def answer (e : T) (yes : Bool) : Option T →₀ ℝ :=
  if yes then event (some e) else event none - event (some e)

theorem bilinear (p : Joint T U) (e : T) (f : U) (i j : Bool) :
    pair p (answer e i) (answer f j) = cell e f (i,j) p := by
  cases i <;> cases j <;>
    simp [answer,map_sub,LinearMap.sub_apply,entry,cell,atTest,total]

theorem order (p : Joint T U) (e : T) (f : U) (i j : Bool) :
    cell f e (j,i) (flip p) = cell e f (i,j) p := by
  cases i <;> cases j <;> simp [cell,atTest,total,flip]
  ring

theorem exhaustive (p : Joint T U) (e : T) (f : U) :
    (∑ i, cell e f i p) = total p := by
  simp [Fintype.sum_prod_type,cell]

theorem nonnegative {p : Joint T U} (hp : p ∈ cone (range (data E))) (e : T) (f : U)
    (i : Outcome) : 0 ≤ cell e f i p := by
  obtain ⟨r,hr,_,⟨z,rfl⟩,rfl⟩ := hp
  rw [map_smul,smul_eq_mul]
  apply mul_nonneg hr
  rcases i with ⟨i,j⟩
  cases i <;> cases j
  · exact sub_nonneg.mpr (E.no z e f).2
  · exact (E.no z e f).1
  · exact sub_nonneg.mpr (E.yes z e f).2
  · exact (E.yes z e f).1

def record (e : T) (f : U) : Joint T U →ₗ[ℝ] Matrix Outcome Outcome ℂ :=
  (Matrix.diagonalLinearMap Outcome ℝ ℂ).comp
    (LinearMap.pi fun i => (Algebra.linearMap ℝ ℂ).comp (cell e f i))

theorem diagonal (p : Joint T U) (e : T) (f : U) (i : Outcome) :
    (record e f p i i).re = cell e f i p := by
  change (Matrix.diagonal (fun j => (cell e f j p : ℂ)) i i).re = _
  rw [Matrix.diagonal_apply_eq,Complex.ofReal_re]

/-- Apply A6 to the actual readout once. Linearity extends the same
physical test to arbitrary weights. -/
theorem grouped (O : Operations (Joint T U)) (same : O.states = range (data E))
    (e : T) (f : U) (a6 : SourceNode.A6 O (record e f))
    (b : Outcome → ℝ) (hb : ∀ i, b i = 0 ∨ b i = 1) :
    ∃ g ∈ O.effects, ∀ p ∈ cone (range (data E)),
      g p = ∑ i, b i * pair p (answer e i.1) (answer f i.2) := by
  obtain ⟨g,hg,eq⟩ := a6 b hb
  refine ⟨g,hg,?_⟩
  rintro _ ⟨r,_,x,hx,rfl⟩
  rw [map_smul,smul_eq_mul,eq x (same.symm ▸ hx),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [diagonal,bilinear,map_smul,smul_eq_mul]
  ring

/-- Every marginal and every yes slice is an actual weighted preparation. -/
theorem slice (h5 : SourceNode.A5 E) {p : Joint T U} (hp : p ∈ cone (range (data E)))
    (i : Option T) : p i ∈ cone (range (row ∘ E.bit)) := by
  cases i with
  | some e => exact (condition E h5 hp e).1
  | none =>
    obtain ⟨r,hr,_,⟨z,rfl⟩,rfl⟩ := hp
    exact ⟨r,hr,_,mem_range_self (E.right z),rfl⟩

/-- The local cones are exactly the projections of the joint cone. -/
theorem local_image [Nonempty S] (h4 : SourceNode.A4 E) (h5 : SourceNode.A5 E) :
    right '' cone (range (data E)) = cone (range (row ∘ E.bit)) := by
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact slice E h5 hp none
  · rintro ⟨r,hr,_,⟨b,rfl⟩,rfl⟩
    obtain ⟨s⟩ := ‹Nonempty S›
    obtain ⟨p,hp,_,h,_⟩ := marginals E h4 s b hr
    exact ⟨p,hp,h⟩

theorem flip_pair (p : Joint T U) (a : Option T →₀ ℝ) (b : Option U →₀ ℝ) :
    pair (flip p) b a = pair p a b := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add i j hi hj => simp only [map_add,LinearMap.add_apply,hi,hj]
  | single i r =>
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
    | single j s =>
      simp [pair,flip,Finsupp.linearCombination_single]
      ring

def SameTest {X I : Type*} (P : X → I → ℝ) (a b : Option I →₀ ℝ) :=
  ∀ x, Finsupp.linearCombination ℝ (row (P x)) a = Finsupp.linearCombination ℝ (row (P x)) b

theorem right_congr (h5 : SourceNode.A5 E) {p : Joint T U} (hp : p ∈ cone (range (data E)))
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
theorem congruent (h5 : SourceNode.A5 E) (rev : SourceNode.A5 (swap E))
    {p : Joint T U} (hp : p ∈ cone (range (data E)))
    {a c : Option T →₀ ℝ} {b d : Option U →₀ ℝ}
    (ha : SameTest E.read a c) (hb : SameTest E.bit b d) :
    pair p a b = pair p c d := by
  rw [right_congr E h5 hp a hb, ← flip_pair, ← flip_pair p c d]
  exact right_congr (swap E) rev (flipped E hp) d ha

theorem independent_swap (h4 : SourceNode.A4 E) : SourceNode.A4 (swap E) := by
  intro b s
  obtain ⟨z,hs,hb⟩ := h4 s b
  exact ⟨z,hb,hs⟩

/-- The local cones are additive as well, since the same marginal map
takes an unrecorded mixture to the mixture of its marginals. -/
theorem local_cone [Nonempty S] [Nonempty B] (O : Operations (Joint T U))
    (same : O.states = range (data E)) (h1 : SourceNode.A1 O) (h4 : SourceNode.A4 E)
    (h5 : SourceNode.A5 E) :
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
end FromAxioms.WeightedTables
