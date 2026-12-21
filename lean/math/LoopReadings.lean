import math.LoopBalance
import math.IteratedReadings

/-!
# A value test for convergence of the microscopic force

The scale h and aspect ratio r may depend on the box. The dimensions
of the test rectangles are 2 floor(h / j) + 1 and 2 r floor(h / j) + 1.
Only convergence for each fixed, sufficiently large j enters. The proof
also identifies the limit as the limit of the resulting coarse values.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open StepIntervals Real Filter Topology

structure Frame where
  f : ℕ → ℕ → ℝ
  L : ℕ
  d : ℕ
  x : ℕ
  y : ℕ

structure Size where
  h : ℕ
  r : ℕ

def Frame.valid (u : Frame) := Surface u.L u.f
def Frame.fine (u : Frame) := (u.d:ℝ)^2 * mixed u.f u.x u.y 0 0
def Frame.sample (u : Frame) (s : Size) (j : ℕ) := reading u.f u.d u.x u.y s.r (s.h/j)
def Frame.factor (u : Frame) (s : Size) := (u.d:ℝ)^2/(s.r*(s.h:ℝ)^2)

structure Allows (u : Frame) (s : Size) (B : ℝ) : Prop where
  height : 0 < s.h
  ratio : 0 < s.r
  width : Fits u.L u.x (6*s.h)
  depth : Fits u.L u.y (6*(s.r*s.h))
  bound : diagonal u.f u.x u.y (6*s.h) (6*(s.r*s.h)) B

theorem Frame.approx {u : Frame} {s : Size} {B A : ℝ} {j : ℕ}
    (d : u.valid) (a : Allows u s B) (z : 0 ≤ B) (c : u.factor s ≤ A) (p : 0 < j) :
    |u.sample s j - u.fine| ≤ 48*exp (28*B)*A/(j:ℝ) := by
  have h := a.height
  have q := a.ratio
  have e := Surface.force_error d a.width a.depth h q (Nat.div_le_self s.h j) z a.bound u.d
  unfold sample fine
  rw [show (u.d:ℝ)^2 * mixed u.f u.x u.y 0 0 = reading u.f u.d u.x u.y s.r 0 by
    simp [reading]]
  refine e.trans ?_
  rw [div_eq_mul_one_div (48*exp (28*B)*A)]
  have b : 0 ≤ u.factor s := by unfold factor; positivity
  have y : ((s.h/j:ℕ):ℝ)/s.h ≤ 1/(j:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast Nat.div_mul_le_self s.h j
  exact mul_le_mul (mul_le_mul_of_nonneg_left c (by positivity)) y (by positivity)
    (mul_nonneg (by positivity) (b.trans c))

variable {X : Type*} {l : Filter X} {t : X → Frame} {m : ℕ → ℝ}

def Probes (l : Filter X) (t : X → Frame) (m : ℕ → ℝ) : Prop :=
  ∃ (s : X → Size) (A B : ℝ), 0 ≤ B ∧
    (∀ᶠ x in l, Allows (t x) (s x) B ∧ (t x).factor (s x) ≤ A) ∧
    ∀ᶠ j in atTop, Tendsto (fun x => (t x).sample (s x) j) l (𝓝 (m j))

theorem Probes.converges [l.NeBot] (a : Probes l t m) (v : ∀ᶠ x in l, (t x).valid) :
    ∃ z, Tendsto (fun x => (t x).fine) l (𝓝 z) ∧ Tendsto m atTop (𝓝 z) := by
  obtain ⟨s,A,B,p,b,g⟩ := a
  refine IteratedReadings.test (g := fun j x => (t x).sample (s x) j) g ?_
  intro ε e
  have k : Tendsto (fun j : ℕ => 48*exp (28*B)*A/(j:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [k.eventually (gt_mem_nhds e),eventually_gt_atTop 0] with j w h
  filter_upwards [v,b] with x d y
  exact (Frame.approx d y.1 p y.2 h).trans w.le

theorem Probes.identified [l.NeBot] (a : Probes l t m) (v : ∀ᶠ x in l, (t x).valid)
    {z : ℝ} (e : Tendsto m atTop (𝓝 z)) :
    Tendsto (fun x => (t x).fine) l (𝓝 z) := by
  obtain ⟨u,h,w⟩ := a.converges v
  rwa [← tendsto_nhds_unique w e]

end
end Theory.LoopBounds
