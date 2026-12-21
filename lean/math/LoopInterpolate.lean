import math.LoopAnchors

/-!
# Passing from rational lengths to moving lengths

The limit at an arbitrary physical length is forced by nearby
rational measurements. Every rounding rule with the prescribed
physical limit has the same value.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open Filter Topology StepIntervals

open Set

variable {X : Type*} {l : Filter X} {L d : X → ℕ} {f : X → ℕ → ℝ}
  {a B : ℝ}

theorem marks.approx (v : marks l d f B) (h : Mesh l d L B)
    (s : ∀ᶠ p in l, Rising (L p) (f p)) (e : a ∈ Ioo 0 B)
    {ε : ℝ} (p : 0 < ε) : ∃ z, ∀ i, approaches l d i a →
      ∀ᶠ x in l, |f x (i x) - z| < ε := by
  obtain ⟨K,c,k,u,w,b⟩ := v.uniform h s e
  obtain ⟨r,r₀,r₁⟩ := exists_rat_btwn (lt_min u (lt_add_of_pos_right a
    (by positivity : 0 < ε/2/K)))
  obtain ⟨r₂,r₃⟩ := lt_min_iff.mp r₁
  obtain ⟨z,t⟩ := v r ⟨e.1.trans r₀,r₂.trans w⟩
  have m : |a-r| * K < ε/2 := by
    rw [abs_of_neg (sub_neg.mpr r₀)]
    exact (lt_div_iff₀ k).mp (by linarith)
  refine ⟨z,?_⟩
  intro i q
  have j := h.tick (e.1.trans r₀).le
  have o := ((Tendsto.sub q j).abs.mul_const K).eventually (gt_mem_nhds m)
  filter_upwards [o,b r r₀.le r₂ i _ q j,Metric.tendsto_nhds.mp t _ (half_pos p)] with x y c₀ c₁
  rw [Real.dist_eq] at c₁
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (c₀.trans_lt y) c₁).trans_eq (add_halves ε))

theorem marks.interpolate [l.NeBot] (v : marks l d f B) (h : Mesh l d L B)
    (s : ∀ᶠ p in l, Rising (L p) (f p)) (e : a ∈ Ioo 0 B) :
    ∃ z, ∀ i, approaches l d i a → Tendsto (fun x => f x (i x)) l (𝓝 z) := by
  let j := fun x => tickAt (d x) a
  have t : approaches l d j a := h.tick e.1.le
  have w : ∃ z, Tendsto (fun x => f x (j x)) l (𝓝 z) := by
    refine IteratedReadings.small_balls fun _ p => ?_
    obtain ⟨z,q⟩ := v.approx h s e p
    exact ⟨z,q j t⟩
  obtain ⟨z,b⟩ := w
  refine ⟨z,fun i q => ?_⟩
  obtain ⟨K,c,_,u,_,r⟩ := v.uniform h s e
  have A := (Tendsto.sub q t).abs.mul_const K
  rw [sub_self,abs_zero,zero_mul] at A
  have m : Tendsto (fun x => f x (i x)-f x (j x)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds A
      (Eventually.of_forall fun _ => abs_nonneg _) (r a le_rfl u _ _ q t)
  simpa only [sub_add_cancel,zero_add] using! m.add b

end
end Theory.LoopBounds
