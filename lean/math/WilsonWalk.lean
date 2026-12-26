import Mathlib
import math.Irreducible

/-!
# Interference of two paths in covariant averaging

An isometry on each move transports the vector at the destination
back to the source. A loop which turns the input vector away from
itself costs a definite fraction of its length in the norm estimate
for the entire average. All other paths are left unrestricted.
-/

set_option autoImplicit false

namespace Theory.WilsonWalk
noncomputable section
open Finset

variable {X J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A fixed set of moves, including a holding step. -/
structure Board (X J : Type*) where
  next : X → J → X
  rest : J
  stay : ∀ x, next x rest = x

structure Rotation (B : Board X J) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  act : X → J → E →ₗᵢ[ℝ] E
  fixed : ∀ x v, act x B.rest v = v

variable {B : Board X J} (T : Rotation B E)

/-- Transport v at y back to w at x along a path of length n. -/
inductive Route : ℕ → X → X → E → E → Prop where
  | zero (x : X) (v : E) : Route 0 x x v v
  | more {n : ℕ} (x : X) (j : J) {y : X} {v w : E} :
      Route n (B.next x j) y v w → Route (n+1) x y v (T.act x j w)

variable {T} {x y z : X} {m n : ℕ} {u v w : E}

theorem Route.join (a : Route T m x y v w) (b : Route T n y z u v) :
    Route T (n+m) x z u w := by
  induction a with
  | zero => exact b
  | more x j _ ih => exact .more x j (ih b)

theorem Route.pad (a : Route T m x y v w) (h : m ≤ n) : Route T n x y v w := by
  induction n,h using Nat.le_induction with
  | base => exact a
  | succ i _ ih =>
    simpa only [T.fixed] using Route.more (T:=T) x B.rest (n:=i)
      (y:=y) (v:=v) (w:=w) (by rw [B.stay]; exact ih)

theorem Route.length (a : Route T m x y v w) : ‖w‖ = ‖v‖ := by
  induction a with
  | zero => rfl
  | more x i _ ih => rw [LinearIsometry.norm_map,ih]

variable [Fintype J]

def Board.chance (_ : Board X J) := (Fintype.card J : ℝ)⁻¹

theorem Board.positive (B : Board X J) : 0 < B.chance := by
  have : Nonempty J := ⟨B.rest⟩
  unfold chance
  positivity

theorem Board.normal (B : Board X J) : B.chance * Fintype.card J = 1 := by
  have : Nonempty J := ⟨B.rest⟩
  exact inv_mul_cancel₀ (by positivity)

def Board.average (B : Board X J) (f : X → ℝ) (x : X) :=
  B.chance * ∑ i, f (B.next x i)

def Board.walk (B : Board X J) (f : X → ℝ) : ℕ → X → ℝ
  | 0 => f
  | n+1 => B.average (B.walk f n)

def Rotation.advance (T : Rotation B E) (f : X → E) (x : X) :=
  B.chance • ∑ i, T.act x i (f (B.next x i))

def Rotation.flow (T : Rotation B E) (f : X → E) : ℕ → X → E
  | 0 => f
  | n+1 => T.advance (T.flow f n)

theorem Board.average_le {f : X → ℝ} {c : ℝ} (h : ∀ j, f (B.next x j) ≤ c) :
    B.average f x ≤ c := by
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=univ) fun i _ => h i)
    B.positive.le).trans
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,B.normal,one_mul]

theorem Rotation.flow_add (T : Rotation B E) (f : X → E) (n m : ℕ) :
    T.flow f (n+m) = T.flow (T.flow f n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ,flow,ih]; rfl

theorem Rotation.advance_norm (T : Rotation B E) (f : X → E) (x : X) :
    ‖T.advance f x‖ ≤ B.average (fun y => ‖f y‖) x := by
  rw [advance,norm_smul,Real.norm_of_nonneg B.positive.le]
  exact mul_le_mul_of_nonneg_left (norm_sum_le_of_le univ fun i _ => (T.act x i).norm_map _ |>.le)
    B.positive.le

theorem Rotation.flow_norm (T : Rotation B E) (f : X → E) (n : ℕ) (x : X) :
    ‖T.flow f n x‖ ≤ B.walk (fun y => ‖f y‖) n x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [flow,Board.walk]
    exact (T.advance_norm _ _).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun _ _ => ih _) B.positive.le)


/-- Keep the contribution to the triangle inequality deficit of
just the specified path. No sign assumption on the other paths. -/
theorem Route.deficit (a : Route T n x y v w) (f : X → E) (e : v = f y)
    (φ : E →ₗ[ℝ] ℝ) (q : ∀ z, φ z ≤ ‖z‖) :
    B.chance^n * (‖f y‖ - φ w) ≤
      B.walk (fun z => ‖f z‖) n x - φ (T.flow f n x) := by
  induction a generalizing φ with
  | zero =>
    rw [e,pow_zero,one_mul]
    exact le_rfl
  | @more n x i y v w a ih =>
    have u := ih e (φ.comp (T.act x i).toLinearMap) (fun z => by
      simpa using q (T.act x i z))
    let D (j : J) := B.walk (fun z => ‖f z‖) n (B.next x j) -
      φ (T.act x j (T.flow f n (B.next x j)))
    have p (j : J) (_ : j ∈ univ) : 0 ≤ D j := by
      unfold D
      apply sub_nonneg.mpr
      apply (q _).trans
      rw [LinearIsometry.norm_map]
      exact T.flow_norm _ _ _
    rw [pow_succ',mul_assoc,Board.walk,Board.average,Rotation.flow,Rotation.advance,
      map_smul,smul_eq_mul,map_sum,← mul_sub,← Finset.sum_sub_distrib]
    exact mul_le_mul_of_nonneg_left
      (u.trans (Finset.single_le_sum p (mem_univ i))) B.positive.le

def Turns (T : Rotation B E) (x : X) (n : ℕ) (δ : ℝ) : Prop :=
  ∀ v, ∃ w, Route T n x x v w ∧ ‖v + w‖ ≤ (2-2*δ) * ‖v‖

/-- Cancellation with a stationary path. The vector f may have
been chosen after seeing the rotations on the entire graph. -/
theorem Turns.loss {δ : ℝ} (a : Turns T x n δ) (f : X → E) :
    ‖T.flow f n x‖ ≤ B.walk (fun z => ‖f z‖) n x - B.chance^n * δ * ‖f x‖ := by
  obtain ⟨w,b,c⟩ := a (f x)
  obtain ⟨L,k,m⟩ := exists_dual_vector'' ℝ (T.flow f n x)
  let φ := L.toLinearMap
  have h (u : E) : φ u ≤ ‖u‖ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using! L.le_of_opNorm_le k u)
  have d : Route T n x x (f x) (f x) := (Route.zero x _).pad (Nat.zero_le n)
  have e := b.deficit f rfl φ h
  have g := d.deficit f rfl φ h
  have z : φ (T.flow f n x) = ‖T.flow f n x‖ := by simpa using! m
  have l := (h _).trans c
  rw [map_add] at l
  linarith only [e,g,z,mul_le_mul_of_nonneg_left l (pow_nonneg B.positive.le n)]



omit [Fintype J] in
theorem holds (T : Rotation B E) (x : X) (n : ℕ) : Turns T x n 0 := by
  intro v
  exact ⟨v,(Route.zero _ _).pad (Nat.zero_le _),by
    simpa only [mul_zero,sub_zero,two_mul] using norm_add_le v v⟩

omit [Fintype J] in
theorem Turns.weaken {δ ε : ℝ} (a : Turns T x n δ) (h : n ≤ m) (c : ε ≤ δ) :
    Turns T x m ε := by
  intro v
  obtain ⟨w,z,b⟩ := a v
  exact ⟨w,z.pad h,b.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩

def Board.Slow (B : Board X J) (height : X → ℕ) :=
  ∀ x j, height x ≤ height (B.next x j) + 1

theorem Board.chance_le (B : Board X J) : B.chance ≤ 1 := by
  have k : (1:ℝ) ≤ Fintype.card J := by
    have : Nonempty J := ⟨B.rest⟩
    exact_mod_cast Fintype.card_pos
  exact inv_le_one_of_one_le₀ k

theorem Board.single {g : J → ℝ} {A : ℝ} (h : ∀ i, g i ≤ A) (i : J) :
    B.chance * ∑ j, g j ≤ A - B.chance * (A - g i) := by
  have k := Finset.single_le_sum (s:=univ) (f:=fun j => A - g j)
    (fun j _ => sub_nonneg.mpr (h j)) (mem_univ i)
  rw [Finset.sum_sub_distrib,Finset.sum_const,card_univ,nsmul_eq_mul] at k
  have u := mul_le_mul_of_nonneg_left k B.positive.le
  rw [mul_sub B.chance _ (∑ j, g j), ← mul_assoc,B.normal] at u
  linarith only [u]

/-- A scalar upper bound which reserves the path that never moves. -/
theorem Board.walk_bound {height : X → ℕ} (c : B.Slow height) {f : X → ℝ}
    {j : ℕ} {A : ℝ} (h : ∀ y, j ≤ height y → f y ≤ A) (r : j+n ≤ height x) :
    B.walk f n x ≤ A - B.chance^n * (A - f x) := by
  induction n generalizing x with
  | zero => simp [walk]
  | succ n ih =>
    have u (i : J) : j+n ≤ height (B.next x i) := by have := c x i; omega
    have w (i : J) : B.walk f n (B.next x i) ≤ A :=
      (ih (u i)).trans (sub_le_self _ (mul_nonneg (pow_nonneg B.positive.le _)
        (sub_nonneg.mpr (h _ (by have := u i; omega)))))
    have t := Board.single (B:=B) w B.rest
    rw [B.stay] at t
    apply t.trans
    rw [pow_succ',mul_assoc]
    apply sub_le_sub_left
    exact mul_le_mul_of_nonneg_left
      (by linarith only [ih (x:=x) (by omega)]) B.positive.le


theorem Rotation.speed {height : X → ℕ} (T : Rotation B E) (c : B.Slow height)
    {f : X → E} (h : ∀ x, 0 < height x → f x = 0) (p : n < height x) :
    T.flow f n x = 0 := by
  induction n generalizing x with
  | zero => exact h _ p
  | succ n ih =>
    rw [flow,advance]
    have r (i : J) : T.flow f n (B.next x i) = 0 := ih (by have := c x i; omega)
    simp only [r,map_zero,sum_const_zero,smul_zero]


end
end Theory.WilsonWalk
