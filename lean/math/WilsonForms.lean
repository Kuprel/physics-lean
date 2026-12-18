import math.WilsonExtrapolation

/-!
# Extrapolating a reflected matrix element

Finite real combinations suffice. Positivity is required only at
time zero. Moving a positive time equally to the two arguments gives
positivity at all greater times. Repeating this argument on successive
vector differences gives every even scalar difference.
-/

set_option autoImplicit false

namespace Theory.WilsonForms
noncomputable section
open WilsonHankel Filter Topology Set

variable {X : Type*}

/-- Finite expressions made out of x - a y. This representation
evaluates directly on continuous functions on a finite box. -/
inductive Combo (X : Type*) where
  | atom (x : X)
  | sub (x : Combo X) (a : ℝ) (y : Combo X)

namespace Combo

def eval {Y : Type*} [Sub Y] [SMul ℝ Y] (f : X → Y) : Combo X → Y
  | atom x => f x
  | sub x a y => eval f x - a • eval f y

def map {Y : Type*} (f : X → Y) : Combo X → Combo Y
  | atom x => atom (f x)
  | sub x a y => sub (map f x) a (map f y)

end Combo

open Combo

def pair (A : X → X → ℝ) (x y : Combo X) :=
  eval (fun u => eval (A u) y) x

variable (A : X → X → ℝ)

theorem atom_pair (x y : X) : pair A (atom x) (atom y) = A x y := rfl

theorem left (x y z : Combo X) (a : ℝ) :
    pair A (sub x a y) z = pair A x z - a * pair A y z := rfl

theorem right (x y z : Combo X) (a : ℝ) :
    pair A z (sub x a y) = pair A z x - a * pair A z y := by
  induction z with
  | atom => rfl
  | sub s b t ih jh => rw [left,left,left,ih,jh]; ring

theorem pair_symm (h : ∀ u v, A u v = A v u) (x y : Combo X) :
    pair A x y = pair A y x := by
  induction x with
  | sub s b t ih jh => rw [left,right,ih,jh]
  | atom u =>
    induction y with
    | atom v => exact h u v
    | sub s b t ih jh => rw [left,right,ih,jh]

theorem pair_bound (h : ∀ u v, A u v = A v u) (p : ∀ x, 0 ≤ pair A x x) (x y : Combo X) :
    pair A x y ^ 2 ≤ pair A x x * pair A y y := by
  have e (t : ℝ) :
      0 ≤ pair A x x - 2*t*pair A x y + t^2*pair A y y := by
    have b := p (sub x t y)
    rw [left,right,right,pair_symm A h y x] at b
    linarith only [b]
  rcases (p y).eq_or_lt with b|b
  · have q : pair A x y = 0 := by
      by_contra d
      have a := e ((pair A x x + 1) / (2*pair A x y))
      rw [← b,mul_zero,add_zero,mul_right_comm,
        mul_div_cancel₀ _ (by positivity)] at a
      linarith
    rw [q,← b]
    norm_num
  have u := e (pair A x y / pair A y y)
  field_simp at u
  linarith

theorem pair_move (B : X → X → ℝ) (f : X → X)
    (e : ∀ u v, A (f u) v = B u v) (x y : Combo X) :
    pair A (x.map f) y = pair B x y := by
  induction x with
  | sub s b t ih jh => rw [Combo.map,left,left,ih,jh]
  | atom u =>
    induction y with
    | atom v => exact e u v
    | sub s b t ih jh => rw [right,right,ih,jh]

theorem pair_eval {Y : Type*} [Sub Y] [SMul ℝ Y] (b : Y → Y → ℝ)
    (l : ∀ u a v w, b (u - a • v) w = b u w - a*b v w)
    (r : ∀ u a v w, b w (u - a • v) = b w u - a*b w v)
    (f : X → Y) (x y : Combo X) :
    pair (fun i j => b (f i) (f j)) x y = b (eval f x) (eval f y) := by
  induction x with
  | sub s a t ih jh => rw [left,ih,jh,eval,l]
  | atom u =>
    induction y with
    | atom v => rfl
    | sub s a t ih jh => rw [right,ih,jh,eval,eval,r]

theorem pair_tendsto {ι : Type*} {l : Filter ι} {B : ι → X → X → ℝ}
    (h : ∀ i j, Tendsto (fun t => B t i j) l (𝓝 (A i j))) (x y : Combo X) :
    Tendsto (fun t => pair (B t) x y) l (𝓝 (pair A x y)) := by
  induction x with
  | sub s a t ih jh =>
    simp only [left]
    exact ih.sub (tendsto_const_nhds.mul jh)
  | atom u =>
    induction y with
    | atom v => exact h u v
    | sub s a t ih jh =>
      simp only [right]
      exact ih.sub (tendsto_const_nhds.mul jh)


/-- Reflection data for a single translation direction. -/
structure Flow (X : Type*) where
  K : ℝ → X → X → ℝ
  move : ℝ → X → X
  symm : ∀ t, 0 ≤ t → ∀ u v, K t u v = K t v u
  add : ∀ t s, 0 ≤ t → 0 ≤ s → ∀ u v, K t (move s u) v = K (t+s) u v
  pos : ∀ x, 0 ≤ pair (K 0) x x
  bounded : ∀ u v, ∃ M : ℝ, ∀ t, 0 ≤ t → |K t u v| ≤ M

namespace Flow
variable (F : Flow X)

def read (t : ℝ) (x y : Combo X) := pair (F.K t) x y

theorem swap {t : ℝ} (p : 0 ≤ t) (x y : Combo X) :
    F.read t x y = F.read t y x := pair_symm _ (F.symm _ p) x y

theorem move_left {s t : ℝ} (p : 0 ≤ t) (q : 0 ≤ s) (x y : Combo X) :
    F.read t (x.map (F.move s)) y = F.read (t+s) x y :=
  pair_move _ _ _ (F.add _ _ p q) x y

theorem move_right {s t : ℝ} (p : 0 ≤ t) (q : 0 ≤ s) (x y : Combo X) :
    F.read t x (y.map (F.move s)) = F.read (t+s) x y := by
  rw [F.swap p,F.move_left p q,F.swap (add_nonneg p q)]

theorem positive {t : ℝ} (p : 0 ≤ t) (x : Combo X) : 0 ≤ F.read t x x := by
  have a : 0 ≤ t/2 := by positivity
  have b : 0 ≤ F.read 0 (x.map (F.move (t/2))) (x.map (F.move (t/2))) := F.pos _
  rwa [F.move_left le_rfl a,zero_add,F.move_right a a,add_halves] at b

theorem abs_bound (x y : Combo X) :
    ∃ M : ℝ, ∀ t, 0 ≤ t → |F.read t x y| ≤ M := by
  induction x with
  | sub s b t ih jh =>
    obtain ⟨A,u⟩ := ih
    obtain ⟨B,v⟩ := jh
    refine ⟨A + |b| * B,fun j a => ?_⟩
    rw [Flow.read,left]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add (u j a) (mul_le_mul_of_nonneg_left (v j a) (abs_nonneg _))
  | atom z =>
    induction y with
    | atom v => exact F.bounded z v
    | sub s b t ih jh =>
      obtain ⟨A,u⟩ := ih
      obtain ⟨B,v⟩ := jh
      refine ⟨A + |b| * B,fun j a => ?_⟩
      rw [Flow.read,right]
      apply (abs_sub _ _).trans
      rw [abs_mul]
      exact add_le_add (u j a) (mul_le_mul_of_nonneg_left (v j a) (abs_nonneg _))


def changeBy (d : ℝ) (x : Combo X) := sub x 1 (x.map (F.move d))

def diag (d : ℝ) (x : Combo X) (i : ℕ) := F.read (i*d) x x

theorem diff_diag {d : ℝ} (hd : 0 ≤ d) (x : Combo X) (i : ℕ) :
    F.diag d (F.changeBy d x) i = dropAt (F.diag d x) 2 i := by
  have p : 0 ≤ (i:ℝ)*d := by positivity
  let t := (i:ℝ)*d
  let y := x.map (F.move d)
  have e : F.read t (sub x 1 y) (sub x 1 y) =
      F.read t x x - F.read t x y - (F.read t y x - F.read t y y) := by
    simp only [Flow.read,left,right,one_mul]
    ring
  rw [diag,changeBy,e]
  dsimp only [y,t]
  rw [F.move_left p hd,F.move_left p hd,F.move_right p hd,F.move_right (add_nonneg p hd) hd]
  simp only [drop_succ,drop_zero,diag,Nat.cast_succ,add_mul,one_mul]

theorem even_diag {d : ℝ} (hd : 0 ≤ d) (x : Combo X) (k i : ℕ) :
    0 ≤ dropAt (F.diag d x) (2*k) i := by
  have e (g : ℕ → ℝ) (n j : ℕ) :
      dropAt g (n+2) j = dropAt (dropAt g 2) n j := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      rw [Nat.succ_add,drop_succ,drop_succ _ n,ih,ih]
  induction k generalizing x i with
  | zero => exact F.positive (by positivity : 0 ≤ (i:ℝ)*d) x
  | succ k ih =>
    rw [Nat.mul_succ,e,← funext (F.diff_diag hd x)]
    exact ih _ _

theorem diagonal_drops {d : ℝ} (hd : 0 ≤ d) (x : Combo X) :
    AllDrops (F.diag d x) := by
  obtain ⟨M,u⟩ := F.abs_bound x x
  exact all_of_even (fun i => u ((i:ℝ)*d) (by positivity)) (F.even_diag hd x)



def average (d : ℝ) (x y : Combo X) (i : ℕ) := (F.diag d x i + F.diag d y i)/2

theorem polarize {d : ℝ} (hd : 0 ≤ d) (x y : Combo X) :
    AllDrops (fun i => F.average d x y i + F.read (i*d) x y) ∧
    AllDrops (fun i => F.average d x y i - F.read (i*d) x y) := by
  have a (z : Combo X) : AllDrops (fun i => F.diag d z i / 2) := by
    have e (k i : ℕ) : dropAt (fun j => F.diag d z j / 2) k i =
        dropAt (F.diag d z) k i / 2 := by
      induction k generalizing i with
      | zero => rfl
      | succ k ih => rw [drop_succ,drop_succ,ih,ih,sub_div]
    intro k i
    rw [e]
    exact div_nonneg (F.diagonal_drops hd z k i) (by norm_num)
  constructor
  · convert a (sub x (-1) y) using 1
    funext i
    simp only [average,diag,Flow.read,left,right]
    rw [pair_symm _ (F.symm _ (by positivity : 0 ≤ (i:ℝ)*d)) y x]
    ring
  · convert a (sub x 1 y) using 1
    funext i
    simp only [average,diag,Flow.read,left,right]
    rw [pair_symm _ (F.symm _ (by positivity : 0 ≤ (i:ℝ)*d)) y x]
    ring

/-- Exponential smallness in the later window continues to the
earlier position. Only the norms of the two initial vectors enter. -/
theorem extrapolate {d : ℝ} (hd : 0 < d) (x y : Combo X)
    {M K : ℝ} (h : (F.read 0 x x + F.read 0 y y)/2 ≤ M) (e : 0 ≤ K)
    (n : ℕ) (v : ∀ t : ℝ, 9*n*d ≤ t → t ≤ 10*n*d → |F.read t x y| ≤ (1/32:ℝ)^n * K) :
    |F.read (8*n*d) x y| ≤ (1/2:ℝ)^n * (M + K) := by
  have p := F.polarize hd.le x y
  have u : F.average d x y 0 ≤ M := by simpa only [average,diag,Nat.cast_zero,zero_mul] using h
  have z := backward_geometric p.1 p.2 u e n
  rw [Nat.cast_mul,Nat.cast_ofNat] at z
  apply z
  intro j a b
  exact v _ (mul_le_mul_of_nonneg_right (by exact_mod_cast a) hd.le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast b) hd.le)


end Flow


end
end Theory.WilsonForms
