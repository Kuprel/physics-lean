import math.OperationalProperties

/-!
# Closure properties of systems of tests

The state set described by linear probability bounds is convex.
Finite spanning sets force a state-preserving surjection to have
finite order, giving its inverse as a positive power. For unrestricted
linear tests, composition, complements and coarse graining follow
directly from the interval bounds.
-/
namespace Theory.OperationModels
open ModelOperations Set
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (O : Operations V)

theorem state_convex (tests : Set (Module.Dual ℝ V)) (u : Module.Dual ℝ V) :
    Convex ℝ {x | u x = 1 ∧ ∀ e ∈ tests, e x ∈ Icc (0:ℝ) 1} := by
  rintro x ⟨hx,px⟩ y ⟨hy,py⟩ a b ha hb hab
  refine ⟨?_,fun e he => ?_⟩
  · simp [hx,hy,hab]
  · rw [map_add,map_smul,map_smul]
    exact convex_Icc (0:ℝ) 1 (px e he) (py e he) ha hb hab

/-- No ambient dimension assumption is needed for the finite-set argument. -/
theorem finite_order (fin : O.states.Finite) (span : Submodule.span ℝ O.states = ⊤)
    {f : Module.End ℝ V} (hf : f ∈ O.changes) : ∃ n : ℕ, f ^ (n+1) = 1 := by
  letI : Finite O.states := fin.to_subtype
  have bij : BijOn f O.states O.states :=
    (fin.surjOn_iff_bijOn_of_mapsTo (moves O hf)).mp (O.onto _ hf).symm.subset
  let e : Equiv.Perm O.states := bij.equiv
  obtain ⟨n,hn,eq⟩ := (isOfFinOrder_of_finite e).exists_pow_eq_one
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have step (i : ℕ) (x : O.states) : (f ^ i) x.val = ((e ^ i) x).val := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',pow_succ']
      change f ((f ^ i) x.val) = (e ((e ^ i) x)).val
      rw [ih]
      rfl
  refine ⟨k, LinearMap.ext_on span fun x hx => ?_⟩
  have h := step (k+1) ⟨x,hx⟩
  rw [eq] at h
  exact h

theorem finite_inverse (fin : O.states.Finite) (span : Submodule.span ℝ O.states = ⊤)
    {f : Module.End ℝ V} (hf : f ∈ O.changes) :
    ∃ g ∈ O.changes, f * g = 1 ∧ g * f = 1 := by
  obtain ⟨n,eq⟩ := finite_order O fin span hf
  exact ⟨f^n, O.changes.pow_mem hf n, (pow_succ' _ _).symm.trans eq,
    (pow_succ _ _).symm.trans eq⟩

/-- Every valid linear rule is available. This is a property of the
chosen mathematical set of tests. -/
def Full : Prop :=
  ∀ e : Module.Dual ℝ V, MapsTo e O.states (Icc 0 1) → e ∈ O.effects

theorem postcompose (h : Full O) {f : Module.End ℝ V} (hf : f ∈ O.changes)
    {e : Module.Dual ℝ V} (he : e ∈ O.effects) :
    e.comp f ∈ O.effects := h _ ((O.valid _ he).comp (moves O hf))

theorem complements (h : Full O) {u : Module.Dual ℝ V} (one : ∀ x ∈ O.states, u x = 1) :
    u ∈ O.effects ∧ ∀ e ∈ O.effects, u - e ∈ O.effects := by
  refine ⟨h _ (fun x hx => by simp [one x hx]),fun e he => h _ ?_⟩
  intro x hx
  obtain ⟨a,b⟩ := O.valid _ he hx
  rw [LinearMap.sub_apply,one x hx]
  exact ⟨sub_nonneg.mpr b,sub_le_self _ a⟩

variable {ι : Type*} [Fintype ι] (C : V →ₗ[ℝ] Matrix ι ι ℂ)

def combine (p : ι → ℝ) : Module.Dual ℝ V where
  toFun x := ∑ i, p i * (C x i i).re
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    simp [Complex.real_smul, Finset.mul_sum, mul_left_comm]

theorem combine_valid (pos : ∀ x ∈ O.states, ∀ i, 0 ≤ (C x i i).re)
    (total : ∀ x ∈ O.states, ∑ i, (C x i i).re = 1)
    {p : ι → ℝ} (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) :
    MapsTo (combine C p) O.states (Icc 0 1) := by
  intro x hx
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i).1 (pos x hx i)
  · rw [← total x hx]
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (pos x hx i) (hp i).2

/-- A state set with only the identity transformation. -/
def rigid (S : Set V) (E : Set (Module.Dual ℝ V))
    (he : ∀ e ∈ E, MapsTo e S (Icc 0 1)) : Operations V where
  states := S
  effects := E
  changes := ⊥
  onto := by
    intro f hf
    have : f = 1 := hf
    subst f
    exact image_id _
  valid := he

def silent (S : Set V) := rigid S ∅ (by simp)

/-- All state-set surjections, without a separate inverse condition. -/
def surjections (S : Set V) : Submonoid (Module.End ℝ V) where
  carrier := {f | f '' S = S}
  one_mem' := image_id _
  mul_mem' := by
    intro f g hf hg
    change (f ∘ g) '' S = S
    rw [image_comp, show g '' S = S from hg]
    exact hf

def mobile (S : Set V) : Operations V where
  states := S
  effects := ∅
  changes := surjections S
  onto _ h := h
  valid := by simp

/-- The only test on this singleton reads zero on the state, although
the linear form itself is nonzero on the larger ambient space. -/
def degenerate : Operations ℝ where
  states := {0}
  effects := {LinearMap.id}
  changes := ⊤
  onto := by simp
  valid := by simp [MapsTo]

end
end Theory.OperationModels
