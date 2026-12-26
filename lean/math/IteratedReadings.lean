import Mathlib
import math.Irreducible

/-!
# Recovering a fine-scale limit from a family of coarse limits

Convergence at each fixed coarse resolution and a bound on the
difference, eventually small at fine resolutions, imply convergence
of the original data. No common convergence rate is required.
A second lemma extracts iterated limits from the nested filter when
the inner limits exist.
-/
namespace Theory.IteratedReadings
noncomputable section
set_option autoImplicit false

open Filter Topology

variable {X Y : Type*} {l : Filter X} {m : Filter Y}

theorem small_balls [l.NeBot] {f : X → ℝ}
    (b : ∀ ε : ℝ, 0 < ε → ∃ z, ∀ᶠ x in l, |f x - z| < ε) :
    ∃ z, Tendsto f l (𝓝 z) := by
  apply cauchy_map_iff_exists_tendsto.mp
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance,fun ε e => ?_⟩
  obtain ⟨z,a⟩ := b (ε/2) (half_pos e)
  refine ⟨Metric.ball z (ε/2),?_,fun x hx y hy => ?_⟩
  · rw [mem_map]
    filter_upwards [a] with x h
    rwa [Set.mem_preimage,Metric.mem_ball,Real.dist_eq]
  exact (dist_triangle_right x y z).trans_lt
    ((add_lt_add (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hy)).trans_eq (add_halves ε))

theorem test [l.NeBot] [m.NeBot] {f : X → ℝ} {g : Y → X → ℝ} {z : Y → ℝ}
    (a : ∀ᶠ y in m, Tendsto (g y) l (𝓝 (z y)))
    (b : ∀ ε : ℝ, 0 < ε → ∀ᶠ y in m, ∀ᶠ x in l, |g y x - f x| ≤ ε) :
    ∃ u, Tendsto f l (𝓝 u) ∧ Tendsto z m (𝓝 u) := by
  have e : ∃ u, Tendsto f l (𝓝 u) := by
    apply small_balls
    intro ε p
    obtain ⟨y,h,q⟩ := (a.and (b (ε/2) (half_pos p))).exists
    refine ⟨z y,?_⟩
    filter_upwards [q,Metric.tendsto_nhds.mp h _ (half_pos p)] with x r s
    rw [abs_sub_comm] at r
    rw [Real.dist_eq] at s
    exact (abs_sub_le _ (g y x) _).trans_lt
      ((add_lt_add_of_le_of_lt r s).trans_eq (add_halves ε))
  obtain ⟨u,d⟩ := e
  refine ⟨u,d,Metric.tendsto_nhds.mpr fun ε p => ?_⟩
  filter_upwards [a,b (ε/2) (half_pos p)] with y h q
  rw [Real.dist_eq]
  exact (le_of_tendsto (h.sub d).abs q).trans_lt (half_lt_self p)

theorem recover [m.NeBot] {f : X → Y → ℝ} {z : ℝ}
    (a : ∀ᶠ x in l, ∃ t, Tendsto (f x) m (𝓝 t))
    (b : Tendsto (fun p : X × Y => f p.1 p.2) (l.curry m) (𝓝 z)) :
    ∃ t, (∀ᶠ x in l, Tendsto (f x) m (𝓝 (t x))) ∧ Tendsto t l (𝓝 z) := by
  have e : ∀ᶠ x in l, Tendsto (f x) m (𝓝 (limUnder m (f x))) :=
    a.mono fun _ h => tendsto_nhds_limUnder h
  refine ⟨fun x => limUnder m (f x),e,Metric.tendsto_nhds.mpr fun ε p => ?_⟩
  have v := eventually_curry_iff.mp (Metric.tendsto_nhds.mp b _ (half_pos p))
  filter_upwards [e,v] with x u q
  exact (le_of_tendsto (u.dist tendsto_const_nhds) (q.mono fun _ h => h.le)).trans_lt
    (half_lt_self p)

end
end Theory.IteratedReadings
