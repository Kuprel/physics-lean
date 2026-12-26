import Mathlib
import math.Irreducible

/-! # Holographic entropy inequalities by cutting and reassembling surfaces

No interval order, dimension or connectedness of the boundary regions is
required. A cut chooses a bulk homology region. With one common regulator,
the interfaces of three cuts can be grouped by the two membership patterns
on their sides. The area of a regrouping is the sum of the interfaces
across which membership changes. Weights may already include 1/(4G).
-/
namespace Theory.HomologyCuts
noncomputable section

abbrev Bits := Bool × Bool × Bool
def diff (a b : Bool) : ℕ := if a = b then 0 else 1
def code {V : Type*} (x y z : V → Bool) (p : V) : Bits := (x p,y p,z p)
def cost (w : Bits → Bits → ℝ) (f : Bits → Bool) :=
  ∑ i, ∑ j, w i j * (diff (f i) (f j) : ℝ)

structure Model (V B : Type*) where
  boundary : B → V
  area : (V → Bool) → ℝ
  entropy : (B → Bool) → ℝ
  minimum : ∀ R, ∃ x, x ∘ boundary = R ∧ area x = entropy R
  lower : ∀ x, entropy (x ∘ boundary) ≤ area x
  interfaces : ∀ x y z, ∃ w : Bits → Bits → ℝ, (∀ i j, 0 ≤ w i j) ∧
    ∀ f, area (f ∘ code x y z) = cost w f

def first (q : Bits) := q.1
def second (q : Bits) := q.2.1
def third (q : Bits) := q.2.2
def meet (q : Bits) := first q && second q
def join (q : Bits) := first q || second q

theorem ssa_bits : ∀ p q : Bits,
    diff (meet p) (meet q) + diff (join p) (join q) ≤
    diff (first p) (first q) + diff (second p) (second q) := by decide

variable {V B : Type*}

theorem submodular_of_interfaces {a : (V → Bool) → ℝ} {x y : V → Bool}
    (h : ∃ w : Bits → Bits → ℝ, (∀ i j, 0 ≤ w i j) ∧
      ∀ f, a (f ∘ code x y y) = cost w f) :
    a (meet ∘ code x y y) + a (join ∘ code x y y) ≤ a x + a y := by
  obtain ⟨w,hw,h⟩ := h
  rw [h meet, h join, show a x = _ from h first,
    show a y = _ from h second]
  simp only [cost, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast ssa_bits i j) (hw i j)

/-- Submodularity, equivalent to strong subadditivity for overlapping regions. -/
theorem strong_subadditivity (M : Model V B) (R S : B → Bool) :
    M.entropy (fun b => R b && S b) + M.entropy (fun b => R b || S b) ≤
      M.entropy R + M.entropy S := by
  obtain ⟨x,rfl,hx⟩ := M.minimum R
  obtain ⟨y,rfl,hy⟩ := M.minimum S
  let p := code x y y
  refine (add_le_add (M.lower (meet ∘ p)) (M.lower (join ∘ p))).trans ?_
  rw [← hx, ← hy]
  exact submodular_of_interfaces (M.interfaces x y y)

def aOnly (q : Bits) := first q && second q && !third q
def bOnly (q : Bits) := first q && !second q && third q
def cOnly (q : Bits) := !first q && second q && third q
def union3 (q : Bits) := first q || second q || third q

theorem mmi_bits : ∀ p q : Bits,
    diff (aOnly p) (aOnly q) + diff (bOnly p) (bOnly q) +
    diff (cOnly p) (cOnly q) + diff (union3 p) (union3 q) ≤
    diff (first p) (first q) + diff (second p) (second q) + diff (third p) (third q) := by
  decide

theorem labels : ∀ a b c : Bool, (a && b) = false → (a && c) = false → (b && c) = false →
    let q := (a || b, a || c, b || c)
    aOnly q = a ∧ bOnly q = b ∧ cOnly q = c ∧ union3 q = (a || b || c) := by decide

/-- Monogamy of mutual information on disjoint boundary regions. -/
def Monogamous (S : (B → Bool) → ℝ) : Prop :=
  ∀ (A B' C : B → Bool)
    (_ab : ∀ i, (A i && B' i) = false) (_ac : ∀ i, (A i && C i) = false)
    (_bc : ∀ i, (B' i && C i) = false),
    S A + S B' + S C + S (fun b => A b || B' b || C b) ≤
      S (fun b => A b || B' b) + S (fun b => A b || C b) +
        S (fun b => B' b || C b)

def RegroupBound (a : (V → Bool) → ℝ) (x y z : V → Bool) : Prop :=
  let p := code x y z
  a (aOnly ∘ p) + a (bOnly ∘ p) + a (cOnly ∘ p) + a (union3 ∘ p) ≤
    a x + a y + a z

theorem regroup_of_interfaces {a : (V → Bool) → ℝ} {x y z : V → Bool}
    (h : ∃ w : Bits → Bits → ℝ, (∀ i j, 0 ≤ w i j) ∧
      ∀ f, a (f ∘ code x y z) = cost w f) : RegroupBound a x y z := by
  obtain ⟨w,hw,h⟩ := h
  unfold RegroupBound
  dsimp only
  rw [h aOnly, h bOnly, h cOnly, h union3,
    show a x = _ from h first, show a y = _ from h second,
    show a z = _ from h third]
  simp only [cost, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast mmi_bits i j) (hw i j)

/-- The same comparison works for discrete weights, continuum regulators
and geometric area. Only the proof of the regrouping estimate changes. -/
theorem monogamy_of_regrouping (boundary : B → V) (S : (B → Bool) → ℝ)
    (a : (V → Bool) → ℝ) (valid : (V → Bool) → Prop) (allowed : (B → Bool) → Prop)
    (minimum : ∀ R, allowed R → ∃ x, x ∘ boundary = R ∧ a x = S R ∧ valid x)
    (lower : ∀ x y z, valid x → valid y → valid z → ∀ f : Bits → Bool,
      S ((f ∘ code x y z) ∘ boundary) ≤ a (f ∘ code x y z))
    (bound : ∀ x y z, valid x → valid y → valid z → RegroupBound a x y z)
    {A B' C : B → Bool} (ab : ∀ i, (A i && B' i) = false) (ac : ∀ i, (A i && C i) = false)
    (bc : ∀ i, (B' i && C i) = false) (h₁ : allowed fun b => A b || B' b)
    (h₂ : allowed fun b => A b || C b) (h₃ : allowed fun b => B' b || C b) :
    S A + S B' + S C + S (fun b => A b || B' b || C b) ≤
      S (fun b => A b || B' b) + S (fun b => A b || C b) + S (fun b => B' b || C b) := by
  obtain ⟨x,hxb,hx,vx⟩ := minimum _ h₁
  obtain ⟨y,hyb,hy,vy⟩ := minimum _ h₂
  obtain ⟨z,hzb,hz,vz⟩ := minimum _ h₃
  let p := code x y z
  have atBoundary (i : B) : aOnly (p (boundary i)) = A i ∧ bOnly (p (boundary i)) = B' i ∧
      cOnly (p (boundary i)) = C i ∧ union3 (p (boundary i)) = (A i || B' i || C i) := by
    have e : p (boundary i) = (A i || B' i, A i || C i, B' i || C i) :=
      Prod.ext (congrFun hxb i) (Prod.ext (congrFun hyb i) (congrFun hzb i))
    rw [e]
    exact labels _ _ _ (ab i) (ac i) (bc i)
  have h := lower x y z vx vy vz
  have bnd := add_le_add (add_le_add (add_le_add (h aOnly)
    (h bOnly)) (h cOnly)) (h union3)
  rw [show (aOnly ∘ p) ∘ boundary = A from funext fun i => (atBoundary i).1,
    show (bOnly ∘ p) ∘ boundary = B' from funext fun i => (atBoundary i).2.1,
    show (cOnly ∘ p) ∘ boundary = C from funext fun i => (atBoundary i).2.2.1,
    show (union3 ∘ p) ∘ boundary = (fun i => A i || B' i || C i) from
      funext fun i => (atBoundary i).2.2.2] at bnd
  rw [← hx,← hy,← hz]
  exact bnd.trans (bound x y z vx vy vz)

theorem monogamy (M : Model V B) : Monogamous M.entropy := fun _ _ _ ab ac bc =>
  monogamy_of_regrouping M.boundary M.entropy M.area (fun _ => True) (fun _ => True)
    (fun R _ => by
      obtain ⟨x,p,q⟩ := M.minimum R
      exact ⟨x,p,q,trivial⟩)
    (fun _ _ _ _ _ _ _ => M.lower _)
    (fun x y z _ _ _ => regroup_of_interfaces (M.interfaces x y z)) ab ac bc trivial trivial trivial

/-- Every finite weighted cell decomposition with marked boundary cells
gives a model. Each edge counts one interface patch and has two endpoints. -/
def finiteModel [Fintype V] {E : Type*} [Fintype E] (boundary : B ↪ V)
    (l r : E → V) (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) : Model V B := by
  classical
  let area := fun x : V → Bool => ∑ e, a e * (diff (x (l e)) (x (r e)) : ℝ)
  have opt (R : B → Bool) : ∃ x, x ∘ boundary = R ∧
      ∀ y, y ∘ boundary = R → area x ≤ area y := by
    let s := Finset.univ.filter (fun x : V → Bool => x ∘ boundary = R)
    have hn : s.Nonempty := by
      refine ⟨Function.extend boundary R (fun _ => false), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, funext fun b => ?_⟩⟩
      exact boundary.injective.extend_apply R _ b
    obtain ⟨x,hx,h⟩ := s.exists_min_image area hn
    exact ⟨x,(Finset.mem_filter.mp hx).2,fun y hy =>
      h y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)⟩
  choose best hb hmin using opt
  refine ⟨boundary,area,fun R => area (best R),fun R => ⟨_,hb R,rfl⟩,
    fun x => hmin _ x rfl,?_⟩
  intro x y z
  let p := code x y z
  let w := fun i j => ∑ e, if p (l e) = i ∧ p (r e) = j then a e else 0
  refine ⟨w,fun i j => Finset.sum_nonneg fun e _ => ?_,?_⟩
  · split <;> simp [ha]
  intro f
  unfold cost
  simp only [w, Finset.sum_mul, ite_mul, zero_mul]
  rw [show (∑ i : Bits, ∑ j : Bits, ∑ e,
      if p (l e) = i ∧ p (r e) = j then a e * (diff (f i) (f j) : ℝ) else 0) =
      ∑ e, ∑ i : Bits, ∑ j : Bits,
      if p (l e) = i ∧ p (r e) = j then a e * (diff (f i) (f j) : ℝ) else 0 from by
    simp_rw [Finset.sum_comm (β := ℝ) (s := (Finset.univ : Finset Bits))
      (t := (Finset.univ : Finset E))]]
  simp [area,p,ite_and,Finset.sum_ite_irrel]
end
end Theory.HomologyCuts
