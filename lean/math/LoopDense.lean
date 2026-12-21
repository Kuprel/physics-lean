import math.LoopInterpolate

/-!
# Recovering moving rectangles from a countable set of sizes

Use the one-dimensional interpolation theorem successively on rows
and columns. The normalization can vary from grid to grid.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open Filter Topology StepIntervals

open Set

variable {X : Type*} {l : Filter X} {L d : X → ℕ}
  {f : X → ℕ → ℕ → ℝ} {a b B : ℝ}

def rationalValues (l : Filter X) (d : X → ℕ) (f : X → ℕ → ℕ → ℝ) (B : ℝ) :=
  ∀ r s : ℚ, (r:ℝ) ∈ Ioo 0 B → (s:ℝ) ∈ Ioo 0 B →
    ∃ z, Tendsto (fun p => f p (tickAt (d p) r) (tickAt (d p) s)) l (𝓝 z)

def physical (l : Filter X) (d : X → ℕ) (f : X → ℕ → ℕ → ℝ) (a b : ℝ) :=
  limUnder l (fun p => f p (tickAt (d p) a) (tickAt (d p) b))

structure Separate (L : ℕ) (v : ℕ → ℕ → ℝ) : Prop where
  horizontal : ∀ j, j ≤ L → Rising L (fun i => v i j)
  vertical : ∀ i, i ≤ L → Rising L (v i)

theorem Surface.separate {n : ℕ} {u : ℕ → ℕ → ℝ} (s : Surface n u) (c : Counter) :
    Separate n (c.apply u) := by
  constructor
  · intro j t i h
    have v := (s.row j t).rising i h
    unfold Counter.apply
    push_cast
    linarith only [v]
  intro i t j h
  have v := (s.col i t).rising j h
  unfold Counter.apply
  push_cast
  linarith only [v]

variable [l.NeBot] (m : Mesh l d L B) (s : ∀ᶠ x in l, Separate (L x) (f x))
  (r : rationalValues l d f B)
include m s r

theorem rationalValues.column (e : a ∈ Ioo 0 B) {i : X → ℕ} (v : approaches l d i a) :
    marks l d (fun p => f p (i p)) B := by
  intro q h
  have w : marks l d (fun p k => f p k (tickAt (d p) q)) B := fun u b => r u q b h
  have t := s.and (m.inside (m.tick h.1.le) h.2)
  obtain ⟨z,k⟩ := w.interpolate m (t.mono fun _ o => o.1.horizontal _ o.2.le) e
  exact ⟨z,k _ v⟩

theorem rationalValues.vertical (e : a ∈ Ioo 0 B) (u : b ∈ Ioo 0 B)
    {i : X → ℕ} (v : approaches l d i a) :
    ∃ z, ∀ j, approaches l d j b → Tendsto (fun p => f p (i p) (j p)) l (𝓝 z) := by
  have t := s.and (m.inside v e.2)
  exact (r.column m s e v).interpolate m (t.mono fun _ o => o.1.vertical _ o.2.le) u

theorem rationalValues.read (e : a ∈ Ioo 0 B) (u : b ∈ Ioo 0 B)
    {i j : X → ℕ} (v : approaches l d i a) (t : approaches l d j b) :
    Tendsto (fun p => f p (i p) (j p)) l (𝓝 (physical l d f a b)) := by
  obtain ⟨y,k⟩ := r.vertical m s e u v
  have w : marks l d (fun p z => f p z (tickAt (d p) b)) B := by
    intro q h
    obtain ⟨z,a₀⟩ := r.vertical m s h u (m.tick h.1.le)
    exact ⟨z,a₀ _ (m.tick u.1.le)⟩
  have n := s.and (m.inside (m.tick u.1.le) u.2)
  obtain ⟨z,A⟩ := w.interpolate m (n.mono fun _ o => o.1.horizontal _ o.2.le) e
  have E : y = z := tendsto_nhds_unique (k _ (m.tick u.1.le)) (A _ v)
  have P : physical l d f a b = z := (A _ (m.tick e.1.le)).limUnder_eq
  rw [P,← E]
  exact k _ t

end
end Theory.LoopBounds
