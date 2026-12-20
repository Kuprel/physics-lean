import math.EventFlashIntegral

/-!
# Fixed source and receiver, arbitrarily many windings

A single flash from strictly between the horizon and the photon
sphere sends outgoing rays to one receiver radius outside the
photon sphere. Deflection is unbounded even at a finite radius.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Real Set Filter Topology intervalIntegral

structure Flash (G : Exterior) where
  s : ℝ
  o : ℝ
  inner : √G.h < s
  below : s < √G.p
  outer : √G.p < o

variable {G : Exterior} {a r s o u v : ℝ}

theorem primitive_delta {f : ℝ → ℝ} (c : ContinuousOn f (Ioi a))
    (x : a < s) (y : a < o) :
    primitive a f o - primitive a f s = ∫ t in s..o, f t := by
  have j := (convex_Ioi a).isPreconnected.ordConnected
  have p : a+1 ∈ Ioi a := lt_add_of_pos_right a one_pos
  exact integral_interval_sub_left (c.mono (j.uIcc_subset p y)).intervalIntegrable
    (c.mono (j.uIcc_subset p x)).intervalIntegrable

theorem zero_valid (G : Exterior) : Valid G 0 := ⟨le_rfl,limit_pos _⟩

@[simp] theorem angle_zero (G : Exterior) (s o : ℝ) : angle G s o 0 = 0 := by
  simp [angle,turnRate]

namespace Flash
variable (F : Flash G)

theorem span : F.s < F.o := F.below.trans F.outer

theorem portion (h : Valid G u) (a : √G.p < r) (b : r < F.o) :
    angle G r F.o u ≤ angle G F.s F.o u := by
  have k := F.below.trans a
  have c := h.clear.turn
  have p := (c.mono (below_arc F.inner)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) k.le
  have q := (c.mono (below_arc (F.inner.trans k))).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) b.le
  have d : 0 ≤ angle G F.s r u := integral_nonneg k.le fun _ t =>
    div_nonneg (div_nonneg h.1 (sq_nonneg _)) (h.clear.positive (F.inner.trans_le t.1)).le
  rw [angle,angle,← integral_add_adjacent_intervals p q]
  exact le_add_of_nonneg_left d

theorem unbounded (M : ℝ) : ∃ u, Valid G u ∧ M < angle G F.s F.o u := by
  have k := limiting G
  have l := limit_pos G
  obtain ⟨r,b,m⟩ := k.turns F.outer (show 0 < |M|+1 by positivity)
  have z : M < angle G r F.o (limit G) := by
    rw [show angle G r F.o (limit G) =
        azimuth G 1 (limit G) F.o - azimuth G 1 (limit G) r from
      (primitive_delta k.clear.turn b.1 F.outer).symm,m]
    linarith only [le_abs_self M]
  have c := (k.clear.continuous b.1 b.2.le l.le).1 (limit G) (right_mem_Icc.mpr l.le)
  obtain ⟨v,h,e⟩ := ((eventually_mem_set.mpr (Ico_mem_nhdsLT l)).and
    ((c.mono_of_mem_nhdsWithin (Icc_mem_nhdsLT l)).tendsto.eventually_const_lt z)).exists
  exact ⟨v,h,e.trans_le (F.portion h b.1 b.2)⟩

theorem comparison (b : Valid G u) (d : Valid G v) (w : u < v) :
    let A := angle G F.s F.o v - angle G F.s F.o u
    let T := travel G F.s F.o v - travel G F.s F.o u
    0 < A ∧ u*A < T ∧ T < v*A := by
  exact ⟨sub_pos.mpr (angle_strict F.inner F.span b d w),
    support F.inner F.span b d w.ne,by linarith only [support F.inner F.span d b w.ne']⟩

end Flash
end
end Theory.EventGeometry.Spherical.Optics
