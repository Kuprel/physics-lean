import math.LoopProbeSizes

/-!
# Physical coordinates for rectangle limits

One affine normalization is allowed for all lengths on a grid.
A change of normalized values by a constant and two perimeter terms
does not affect the two diagonal tests or the measured force.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open Filter Topology StepIntervals

structure Counter where
  constant : ℝ
  space : ℝ
  duration : ℝ

def Counter.apply (c : Counter) (f : ℕ → ℕ → ℝ) (i j : ℕ) :=
  f i j + c.constant + c.space*i + c.duration*j

def comb (f : ℕ → ℕ → ℝ) (i k j l : ℕ) :=
  f k j + f i l - f i j - f k l

theorem Counter.cross (c : Counter) (f : ℕ → ℕ → ℝ) (i k j l : ℕ) :
    comb (c.apply f) i k j l = comb f i k j l := by
  unfold comb Counter.apply
  ring

def opposite (f : ℕ → ℕ → ℝ) (x y a b : ℕ) :=
  f (x-a) (y-b) + f (x+a) (y+b) - 2*f x y

def otherPair (f : ℕ → ℕ → ℝ) (x y a b : ℕ) :=
  f (x-a) (y+b) + f (x+a) (y-b) - 2*f x y

theorem Counter.diagonals (c : Counter) (f : ℕ → ℕ → ℝ) {x y a b : ℕ}
    (s : a ≤ x) (t : b ≤ y) :
    opposite (c.apply f) x y a b = opposite f x y a b ∧
    otherPair (c.apply f) x y a b = otherPair f x y a b := by
  unfold opposite otherPair Counter.apply
  rw [Nat.cast_sub s,Nat.cast_sub t]
  push_cast
  constructor <;> ring

def reachSize (R T : ℕ) := R + 2*T + 2

def interiorPoint (R T : ℕ) (x : ℝ) := 0 < x ∧ x < reachSize R T

variable {X : Type*} {l : Filter X} {d : X → ℕ} {R T : ℕ}

def approaches (l : Filter X) (d i : X → ℕ) (a : ℝ) :=
  Tendsto (fun p => (i p:ℝ)/d p) l (𝓝 a)

structure Grid (l : Filter X) (u : X → Frame) (c : X → Counter)
    (G : ℝ → ℝ → ℝ) (R T : ℕ) : Prop where
  mesh : Tendsto (fun p => (u p).d) l atTop
  left : ∀ p, (u p).x = R*(u p).d
  down : ∀ p, (u p).y = T*(u p).d
  room : ∀ᶠ p in l, reachSize R T * (u p).d ≤ (u p).L
  read : ∀ {i j : X → ℕ} {a b : ℝ}, interiorPoint R T a → interiorPoint R T b →
    approaches l (fun p => (u p).d) i a → approaches l (fun p => (u p).d) j b →
    Tendsto (fun p => (c p).apply (u p).f (i p) (j p)) l (𝓝 (G a b))

variable (h : Tendsto d l atTop) {i : X → ℕ} {a : ℝ}

include h in
theorem whole (k : ℕ) : approaches l d (fun p => k*d p) k := by
  apply tendsto_const_nhds.congr'
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with p t
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity : (d p:ℝ) ≠ 0)]

theorem approaches.scale (r : approaches l d i a) (k : ℕ) :
    approaches l d (fun p => k*i p) (k*a) := by
  apply (Tendsto.const_mul (k:ℝ) r).congr
  intro p
  rw [Nat.cast_mul,mul_div_assoc]

include h in
theorem approaches.lower (r : approaches l d i a) (k : ℕ) (p : a < k) :
    approaches l d (fun x => k*d x-i x) (k-a) := by
  have e := whole h k
  refine (Tendsto.sub e r).congr' ?_
  filter_upwards [Tendsto.eventually_lt r e p,h.eventually (eventually_gt_atTop 0)] with x t b
  have m : i x ≤ k*d x := by
    exact_mod_cast ((div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<d x)).mp t.le)
  rw [Nat.cast_sub m,sub_div]

include h in
theorem approaches.upper (r : approaches l d i a) (k b : ℕ) :
    approaches l d (fun x => k*d x+i x+b) (k+a) := by
  have w := (tendsto_const_nhds (x:=(b:ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp h)
  have v := (Tendsto.add (whole h k) r).add w
  rw [add_zero] at v
  apply v.congr
  intro x
  simp only [Function.comp_apply,Nat.cast_add,add_div]

end
end Theory.LoopBounds
