import math.BitGeometry

/-!
# The cone of weighted probability tables

Use an extra index for the certain test. Its value records the weight,
so a nonzero preparation determines both its weight and its normalized
table. No finite-dimensional hypothesis on distant laboratories is
needed for the cone or for bilinearity.
-/
namespace Theory.WeightedTables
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
/-- Convex mixtures in a normalized slice are exactly addition in its cone.
No closure in a topology, finite dimension or selection of joint marginals
enters the equivalence. -/
theorem cone_iff {K : Set V} (w : Module.Dual ℝ V) (hw : ∀ y ∈ K, w y = 1) :
    K.Nonempty ∧ Convex ℝ K ↔
    (0 : V) ∈ cone K ∧ (∀ x ∈ cone K, ∀ y ∈ cone K, x + y ∈ cone K) ∧
    (∀ x ∈ cone K, ∀ t : ℝ, 0 ≤ t → t • x ∈ cone K) ∧
    ∀ x ∈ cone K, x ≠ 0 → 0 < w x := by
  constructor
  · rintro ⟨ne,cv⟩
    exact ⟨zero ne,fun _ hx _ hy => plus cv hx hy,fun _ hx _ ht => scale hx ht,
      fun _ hx hn => positive w hw hx hn⟩
  · rintro ⟨⟨_,_,x,hx,_⟩,add,_,_⟩
    refine ⟨⟨x,hx⟩,?_⟩
    intro a ha b hb r t hr ht h
    refine (normalized w hw).mp ⟨add _ ⟨r,hr,a,ha,rfl⟩ _ ⟨t,ht,b,hb,rfl⟩,?_⟩
    simpa [hw a ha,hw b hb] using h

/-- A linear weight strictly separates the nonzero rays from their negatives. -/
theorem pointed {K : Set V} (w : Module.Dual ℝ V) (hw : ∀ y ∈ K, w y = 1)
    {x : V} (hx : x ∈ cone K) (hn : -x ∈ cone K) : x = 0 := by
  by_contra h
  have hneg := positive w hw hn (neg_ne_zero.mpr h)
  rw [map_neg] at hneg
  exact (not_lt_of_ge (positive w hw hx h).le) (neg_pos.mp hneg)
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

/-- Projecting the normalized joint tables gives exactly the realizable
local rows. Surjectivity of the corresponding marginal suffices. -/
theorem right_image (onto : Function.Surjective E.right) :
    right '' cone (range (data E)) = cone (range (row ∘ E.bit)) := by
  ext p
  constructor
  · rintro ⟨_,⟨r,hr,_,⟨z,rfl⟩,rfl⟩,rfl⟩
    exact ⟨r,hr,_,mem_range_self (E.right z),rfl⟩
  · rintro ⟨r,hr,_,⟨b,rfl⟩,rfl⟩
    obtain ⟨z,rfl⟩ := onto b
    exact ⟨_,⟨r,hr,_,mem_range_self z,rfl⟩,rfl⟩

theorem left_image (onto : Function.Surjective E.left) :
    left '' cone (range (data E)) = cone (range (row ∘ E.read)) := by
  ext p
  constructor
  · rintro ⟨_,⟨r,hr,_,⟨z,rfl⟩,rfl⟩,rfl⟩
    refine ⟨r,hr,_,mem_range_self (E.left z),?_⟩
    funext i
    cases i <;> rfl
  · rintro ⟨r,hr,_,⟨s,rfl⟩,rfl⟩
    obtain ⟨z,rfl⟩ := onto s
    refine ⟨_,⟨r,hr,_,mem_range_self z,rfl⟩,?_⟩
    funext i
    cases i <;> rfl

theorem units (p : Joint T U) :
    p ∈ cone (range (data E)) ∧ total p = 1 ↔ p ∈ range (data E) :=
  normalized total (by rintro _ ⟨z,rfl⟩; rfl)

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

/-- Both lab orders describe the transpose of exactly the same data. -/
def flip (p : Joint T U) : Joint U T := fun j i => p i j

theorem flipped {p : Joint T U} (hp : p ∈ cone (range (data E))) :
    flip p ∈ cone (range (data (swap E))) := by
  obtain ⟨r,hr,_,⟨z,rfl⟩,rfl⟩ := hp
  refine ⟨r,hr,_,mem_range_self z,?_⟩
  funext j i
  exact congrArg (r * ·) (data_swap E z i j).symm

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
end
end Theory.WeightedTables
