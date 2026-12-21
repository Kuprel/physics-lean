import math.LoopCharts

/-!
# Identifying the normalized infinite-volume values

For any two positive physical lengths both inner limits exist.
The logarithmic normalization can be chosen independently on each
box, as long as it is common to the rectangle sizes in that box.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open Filter Topology StepIntervals

open Set UnsolvedTargets.Infrared
attribute [local instance] inhabited_boxes

theorem Grid.at_size {X : Type*} {l : Filter X} {u : X → Frame}
    {c : X → Counter} {G : ℝ → ℝ → ℝ} {R T : ℕ}
    (g : Grid l u c G R T) {x y : ℝ} (a : interiorPoint R T x) (b : interiorPoint R T y) :
    Tendsto (fun p => (c p).apply (u p).f (tickAt (u p).d x) (tickAt (u p).d y)) l
      (𝓝 (G x y)) := by
  have m := make_mesh g.mesh g.room
  exact g.read a b (m.tick a.1.le) (m.tick b.1.le)

variable {p : Loops} {c : ℕ → ℕ → Counter} {L : ℕ → ℕ → ℕ}

theorem Layout.values (a : Layout p L) (r : RationalLimits p c)
    {x y : ℝ} (u : 0 < x) (v : 0 < y) :
    (∀ᶠ w in atTop, Tendsto (rounded p c x y w) atTop (𝓝 (periodValue p c w x y))) ∧
    Tendsto (fun w => periodValue p c w x y) atTop (𝓝 (volumeValue p c x y)) := by
  obtain ⟨K,k⟩ := exists_nat_gt (max x y)
  have b : max x y < reachSize K 1 :=
    k.trans_le (by exact_mod_cast (show K ≤ reachSize K 1 by unfold reachSize; omega))
  have s : interiorPoint K 1 x := ⟨u,(le_max_left _ _).trans_lt b⟩
  have t : interiorPoint K 1 y := ⟨v,(le_max_right _ _).trans_lt b⟩
  have h : ∀ᶠ w in atTop, Tendsto (rounded p c x y w) atTop (𝓝 (periodValue p c w x y)) :=
    (a.fixed r K 1).mono fun _ g => g.at_size s t
  have q := (a.combined r K 1).at_size s t
  obtain ⟨f,j,w⟩ := IteratedReadings.recover (m:=atTop) (f:=rounded p c x y)
    (h.mono fun _ e => ⟨_,e⟩) q
  refine ⟨h,w.congr' ?_⟩
  filter_upwards [h,j] with z d e
  exact tendsto_nhds_unique e d

theorem Layout.macroscopic (a : Layout p L) (r : RationalLimits p c) (R : ℕ) :
    Macroscopic (frames p L R) c (periodValue p c) (volumeValue p c) R :=
  ⟨fun T _ => a.fixed r R T,fun _ _ w t => (a.values r w t).2⟩

theorem Layout.inner (a : Layout p L) (r : RationalLimits p c) {R : ℕ} (w : 0 < R)
    (h : Represents p R (frames p L R)) :
    ∀ᶠ T in atTop, ∃ z, infiniteBox (p.force R T) z :=
  (a.macroscopic r R).inner w h

end
end Theory.LoopBounds
