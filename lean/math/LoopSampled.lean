import math.LoopDiagonals
import math.LoopOrdered

/-!
# Passing physical measurements through nested limits

Only the opposite corners and the four-point differences have to
converge at the next stage. Each reading uses one fixed resolution,
so the required threshold in the inner limit can vary freely.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open Filter Topology StepIntervals

variable {X Y : Type*} {l : Filter X} {m : Filter Y}
  {u : X → Frame} {q : X → ℕ} {H : ℝ → ℝ → ℝ}

def fitting (u : Frame) (q : ℕ) :=
  0 < q ∧ Fits u.L u.x (6*(u.d/q)) ∧ Fits u.L u.y (6*(q^2*(u.d/q)))

structure Sampled (l : Filter X) (u : X → Frame) (q : X → ℕ) (H : ℝ → ℝ → ℝ) : Prop where
  fine : Tendsto (fun x => (u x).d/q x) l atTop
  fits : ∀ᶠ x in l, fitting (u x) (q x)
  unit : Tendsto (fun x => (u x).factor (ruler (q x) (u x).d)) l (𝓝 1)
  main : Tendsto (fun x => (u x).dMain (q x)) l (𝓝 (wideMain H))
  side : Tendsto (fun x => (u x).dSide (q x)) l (𝓝 (wideSide H))
  cross : ∀ j : ℕ, 0 < j →
    Tendsto (fun x => (u x).cross (ruler (q x) (u x).d) j) l (𝓝 (signedCross H (1/j)))

theorem Grid.samples {c : X → Counter} {G : ℝ → ℝ → ℝ} {R T k : ℕ}
    (g : Grid l u c G R T) (h : Large R T k) :
    Sampled l u (fun _ => k) (offset G R T k) := by
  obtain ⟨a,b⟩ := g.diagonal_limits h
  exact ⟨fine_div g.mesh h.positive,(g.fits h).mono fun _ f => ⟨h.positive,f⟩,
    factor_one g.mesh h.positive,a,b,fun _ j => g.cross h j⟩

theorem Sampled.probes (s : Sampled l u q H) :
    Probes l u (fun j => 1*signedCross H (1/j)/(2/(j:ℝ))^2) := by
  let B := |wideMain H|+|wideSide H|+1
  have a : wideMain H < 2*B := by
    unfold B
    linarith only [abs_nonneg (wideMain H),abs_nonneg (wideSide H),le_abs_self (wideMain H)]
  have b : wideSide H < 2*B := by
    unfold B
    linarith only [abs_nonneg (wideMain H),abs_nonneg (wideSide H),le_abs_self (wideSide H)]
  refine probes_of_cross (s:=fun x => ruler (q x) (u x).d) (c:=fun j => signedCross H (1/j))
    (by unfold B; positivity : 0 ≤ B) s.fine ?_ s.unit ?_
  · filter_upwards [s.fits,s.fine.eventually (eventually_gt_atTop 0),
      s.main.eventually (gt_mem_nhds a),s.side.eventually (gt_mem_nhds b)] with x w h i j
    exact ⟨h,pow_pos w.1 _,w.2.1,w.2.2,i.le,j.le⟩
  filter_upwards [eventually_gt_atTop 0] with j h
  exact s.cross j h

structure Five (l : Filter X) (g : X → ℝ → ℝ → ℝ) (H : ℝ → ℝ → ℝ) : Prop where
  main : Tendsto (fun x => wideMain (g x)) l (𝓝 (wideMain H))
  side : Tendsto (fun x => wideSide (g x)) l (𝓝 (wideSide H))
  cross : ∀ j : ℕ, 0 < j →
    Tendsto (fun x => signedCross (g x) (1/j)) l (𝓝 (signedCross H (1/j)))

theorem merge {t : X × Y → Frame} {w : X × Y → ℕ} {g : X → ℝ → ℝ → ℝ}
    (f : ∀ᶠ x in l, Sampled m (fun y => t (x,y)) (fun y => w (x,y)) (g x))
    (e : Five l g H) : Sampled (l.curry m) t w H := by
  constructor
  · apply tendsto_atTop.2
    intro a
    exact eventually_curry_iff.mpr (f.mono fun _ h => h.fine.eventually (eventually_ge_atTop a))
  · exact eventually_curry_iff.mpr (f.mono fun _ h => h.fits)
  · exact Theory.Creutz.iterated (f:=fun x y => (t (x,y)).factor (ruler (w (x,y)) (t (x,y)).d))
      (f.mono fun _ h => h.unit) tendsto_const_nhds
  · exact Theory.Creutz.iterated (f:=fun x y => (t (x,y)).dMain (w (x,y)))
      (f.mono fun _ h => h.main) e.main
  · exact Theory.Creutz.iterated (f:=fun x y => (t (x,y)).dSide (w (x,y)))
      (f.mono fun _ h => h.side) e.side
  intro j a
  exact Theory.Creutz.iterated (f:=fun x y => (t (x,y)).cross (ruler (w (x,y)) (t (x,y)).d) j)
    (f.mono fun _ h => h.cross j a) (e.cross j a)

end
end Theory.LoopBounds
