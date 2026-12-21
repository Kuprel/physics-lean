import math.LoopSampled

/-!
# Two inner limits from ordinary rectangle values

At a fixed period, require convergence even when a rectangle is
rounded to nearby lattice lengths. For the next limit only pointwise
convergence on positive physical rectangles is used.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open Filter Topology StepIntervals

open UnsolvedTargets.Infrared

theorem Five.of_points {X : Type*} {l : Filter X} {g : X → ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    (a : ∀ s t : ℝ, |s| ≤ 6 → |t| ≤ 6 → Tendsto (fun x => g x s t) l (𝓝 (H s t))) :
    Five l g H := by
  have p : |(6:ℝ)| ≤ 6 := by norm_num
  have q : |(-6:ℝ)| ≤ 6 := by norm_num
  have z := (a 0 0 (by norm_num) (by norm_num)).const_mul 2
  refine ⟨((a _ _ q q).add (a _ _ p p)).sub z,((a _ _ q p).add (a _ _ p q)).sub z,?_⟩
  intro j h
  have y : |1/(j:ℝ)| ≤ 6 := by
    rw [abs_of_pos (by positivity)]
    exact (div_le_self zero_le_one (by exact_mod_cast h)).trans (by norm_num)
  have w : |-(1/(j:ℝ))| ≤ 6 := by rwa [abs_neg]
  exact (((a _ _ y w).add (a _ _ w y)).sub (a _ _ w w)).sub (a _ _ y y)

structure Macroscopic (u : Box → Frame) (c : ℕ → ℕ → Counter)
    (g : ℕ → ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ) (R : ℕ) : Prop where
  fixed : ∀ T : ℕ, 0 < T → ∀ᶠ v in atTop,
    Grid atTop (fun n => u (T,v,n)) (c v) (g v) R T
  infinite : ∀ x y : ℝ, 0 < x → 0 < y → Tendsto (fun v => g v x y) atTop (𝓝 (G x y))

variable {u : Box → Frame} {c : ℕ → ℕ → Counter} {g : ℕ → ℝ → ℝ → ℝ}
  {G : ℝ → ℝ → ℝ} {R T q : ℕ}

theorem Large.time (h : Large R T q) : 0 < T := by
  have := h.positive
  have := h.height
  omega

theorem Macroscopic.five (d : Macroscopic u c g G R) (h : Large R T q) :
    Five atTop (fun v => offset (g v) R T q) (offset G R T q) := by
  apply Five.of_points
  intro s t i j
  have l := (abs_le.mp i).1
  have b := (abs_le.mp j).1
  obtain ⟨w,r,_⟩ := h.around (by norm_num : (0:ℝ) ≤ 6) le_rfl
  apply d.infinite
  · have a := div_le_div_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) q)
    rw [neg_div] at a
    linarith
  have a := mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) q)
  linarith

theorem Macroscopic.boxes (d : Macroscopic u c g G R) (h : Large R T q) :
    Sampled LoopBounds.boxes (fun x => u (T,x)) (fun _ => q) (offset G R T q) :=
  merge (t:=fun x => u (T,x)) (w:=fun _ => q)
    ((d.fixed T h.time).mono fun _ a => a.samples h) (d.five h)

theorem Macroscopic.slices (d : Macroscopic u c g G R) (p : 0 < R) : Slices u := by
  filter_upwards [eventually_ge_atTop (12*12:ℕ)] with T h
  have z : Large R T 12 := ⟨p,le_rfl,h⟩
  exact ⟨(d.fixed T z.time).mono fun _ b => b.probes z,_,(d.boxes z).probes⟩

theorem Macroscopic.inner (d : Macroscopic u c g G R) (p : 0 < R) {w : Loops}
    (e : Represents w R u) :
    ∀ᶠ T in atTop, ∃ z, infiniteBox (w.force R T) z :=
  (d.slices p).limits e

end
end Theory.LoopBounds
