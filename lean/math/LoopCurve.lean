import math.LoopAnchors

/-!
# Convexity of the limiting curve

The rational measurements give continuous physical coordinates.
Passing two adjacent secants to the limit needs convergence at
only their three endpoints.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open Filter Topology StepIntervals

open Set

variable {X : Type*} {l : Filter X} {d L : X → ℕ} {v : X → ℕ → ℝ} {g : ℝ → ℝ}

theorem adjacent_chords {f : ℕ → ℝ} {D n i j k : ℕ}
    (s : Rising n f) (p : 0 < D) (u : i < j) (w : j < k) (b : k ≤ n) :
    chord f D i j ≤ chord f D j k := by
  have r : j < n := w.trans_le b
  apply le_trans (b:=incline f D j)
  · rw [chord,div_le_iff₀ (sub_pos.mpr ((coord_less p).mpr u))]
    linarith only [physical_support s p r (show i ≤ n by omega)]
  rw [chord,le_div_iff₀ (sub_pos.mpr ((coord_less p).mpr w))]
  linarith only [physical_support s p r b]

theorem tick_limit (m : Tendsto d l atTop) {a : ℝ} (e : 0 < a) :
    Tendsto (fun p => coord (d p) (tickAt (d p) a)) l (𝓝 a) :=
  (tendsto_nat_floor_mul_div_atTop e.le).comp (tendsto_natCast_atTop_atTop.comp m)

theorem convex_limit [l.NeBot] (m : Tendsto d l atTop)
    (room : ∀ a : ℝ, 0 < a → ∀ᶠ p in l, tickAt (d p) a ≤ L p)
    (h : ∀ᶠ p in l, Rising (L p) (v p))
    (t : ∀ a : ℝ, 0 < a → Tendsto (fun p => v p (tickAt (d p) a)) l (𝓝 (g a))) :
    ConvexOn ℝ (Ioi 0) g := by
  apply convexOn_of_slope_mono_adjacent (convex_Ioi _)
  intro x y z hx hz u w
  have b := tick_limit m hx
  have e := tick_limit m (lt_trans hx u)
  have r := tick_limit m hz
  have X₀ := t x hx
  have Y₀ := t y (lt_trans hx u)
  have Z₀ := t z hz
  refine le_of_tendsto_of_tendsto ((Y₀.sub X₀).div (e.sub b) (sub_pos.mpr u).ne')
    ((Z₀.sub Y₀).div (r.sub e) (sub_pos.mpr w).ne') ?_
  filter_upwards [m.eventually (eventually_gt_atTop 0),h,room z hz,b.eventually_lt e u,
    e.eventually_lt r w] with p a s q i j
  exact adjacent_chords s a ((coord_less a).mp i) ((coord_less a).mp j) q

end
end Theory.LoopBounds
