import math.LoopCurve

/-!
# Moving secants of converging convex functions

At a differentiability point of the limit, arbitrarily short secants
of the approximants have the correct slope. Pointwise convergence
suffices. The approximants need no differentiability assumption.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open Filter Topology StepIntervals

open Set

variable {X : Type*} {l : Filter X} {f : X → ℝ → ℝ} {g : ℝ → ℝ}
  {a b r : ℝ} {u : X → ℝ}

def Pointwise (l : Filter X) (f : X → ℝ → ℝ) (g : ℝ → ℝ) :=
  ∀ x, 0 < x → Tendsto (fun p => f p x) l (𝓝 (g x))

theorem Pointwise.fixed (v : Pointwise l f g) (p : 0 < a) (q : 0 < b) :
    Tendsto (fun x => slope (f x) a b) l (𝓝 (slope g a b)) := by
  simp only [slope_def_field]
  exact ((v _ q).sub (v _ p)).div_const _

theorem Pointwise.convex [l.NeBot] (v : Pointwise l f g)
    (s : ∀ᶠ x in l, ConvexOn ℝ (Ioi 0) (f x)) : ConvexOn ℝ (Ioi 0) g := by
  apply convexOn_of_slope_mono_adjacent (convex_Ioi _)
  intro x y z hx hz t h
  have p := lt_trans hx t
  refine le_of_tendsto_of_tendsto ((v _ p).sub (v _ hx) |>.div_const (y-x))
    ((v _ hz).sub (v _ p) |>.div_const (z-y)) ?_
  exact s.mono fun _ c => c.slope_mono_adjacent hx hz t h

theorem Pointwise.moving (v : Pointwise l f g)
    (s : ∀ᶠ x in l, ConvexOn ℝ (Ioi 0) (f x)) (p : 0 < a)
    (d : HasDerivAt g r a) (t : Tendsto u l (𝓝 a)) (e : ∀ᶠ x in l, u x ≠ a) :
    Tendsto (fun x => slope (f x) a (u x)) l (𝓝 r) := by
  have k := hasDerivAt_iff_tendsto_slope.mp d
  have z := t.eventually (lt_mem_nhds p)
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b h
    have m := k.mono_left (nhdsLT_le_nhdsNE a)
    obtain ⟨w,h₀,h₁,q⟩ := ((m.eventually (lt_mem_nhds h)).and
      ((eventually_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds
        (show ∀ᶠ x in 𝓝 a, 0 < x from lt_mem_nhds p)))).exists
    have y : w < a := h₁
    filter_upwards [s,z,e,t.eventually (lt_mem_nhds y),
      (v.fixed p q).eventually (lt_mem_nhds h₀)] with x c n i j l₀
    exact lt_of_lt_of_le l₀ (c.slope_mono p ⟨q,y.ne⟩ ⟨n,i⟩ (le_of_lt j))
  intro b h
  have m := k.mono_left (nhdsGT_le_nhdsNE a)
  obtain ⟨w,h₀,h₁⟩ := ((m.eventually (gt_mem_nhds h)).and eventually_mem_nhdsWithin).exists
  have y : a < w := h₁
  have q := p.trans y
  filter_upwards [s,z,e,t.eventually (gt_mem_nhds y),
    (v.fixed p q).eventually (gt_mem_nhds h₀)] with x c n i j l₀
  exact lt_of_le_of_lt (c.slope_mono p ⟨n,i⟩ ⟨q,y.ne'⟩ (le_of_lt j)) l₀

end
end Theory.LoopBounds
