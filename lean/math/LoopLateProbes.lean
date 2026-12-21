import math.LoopTimeBound

/-!
# The large-time test from a bounded time defect

The cutoff and volume limits need only point values. For the final
limit, take a spatial interval of width proportional to 1/T and a
time interval of width proportional to T. The area is fixed for each
resolution.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open Filter Topology StepIntervals

open UnsolvedTargets.Infrared
variable {u : Box → Frame} {H : ℕ → ℝ → ℝ → ℝ} {F : ℝ}

def sampleAt (T : ℕ) (u : Frame) := ruler (stretch T) u.d

theorem late_probes (f : ∀ᶠ T in atTop,
    Sampled boxes (fun y => u (T,y)) (fun _ => stretch T) (H T))
    (b : CornersBounded H)
    (a : ∀ v : ℝ, |v| ≤ 6 →
      Tendsto (fun T => signedCross (H T) v) atTop (𝓝 ((2*v)^2*F))) :
    ∃ m, Probes late u m ∧ Tendsto m atTop (𝓝 F) := by
  obtain ⟨B,z,e⟩ := b
  let c := fun j : ℕ => (2*(1/(j:ℝ)))^2*F
  let s := fun x : Box => sampleAt x.1 (u x)
  refine ⟨_,probes_of_cross (s:=s) (A:=1) (c:=c) z ?_ ?_ ?_ ?_,?_⟩
  · apply tendsto_atTop.2
    intro n
    exact eventually_curry_iff.mpr (f.mono fun _ h => h.fine.eventually (eventually_ge_atTop n))
  · refine eventually_curry_iff.mpr ?_
    filter_upwards [f,e] with T t k
    filter_upwards [t.fits,t.fine.eventually (eventually_gt_atTop 0),
      t.main.eventually (gt_mem_nhds k.1),t.side.eventually (gt_mem_nhds k.2)] with y w j v r
    exact ⟨j,pow_pos w.1 _,w.2.1,w.2.2,v.le,r.le⟩
  · exact Theory.Creutz.iterated (l:=atTop) (m:=boxes)
      (f:=fun T y => (u (T,y)).factor (sampleAt T (u (T,y))))
      (f.mono fun _ h => h.unit) tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with j h
    have k : |1/(j:ℝ)| ≤ 6 := by
      rw [abs_of_pos (by positivity)]
      exact (div_le_self zero_le_one (by exact_mod_cast h)).trans (by norm_num)
    exact Theory.Creutz.iterated (l:=atTop) (m:=boxes)
      (f:=fun T y => (u (T,y)).cross (sampleAt T (u (T,y))) j)
      (f.mono fun _ e => e.cross j h) (a _ k)
  refine (tendsto_const_nhds (x:=F)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with j h
  unfold c
  field_simp

variable {c : ℕ → ℕ → Counter} {g : ℕ → ℝ → ℝ → ℝ}
  {G : ℝ → ℝ → ℝ} {V : ℝ → ℝ} {R : ℕ}

theorem Macroscopic.tested (m : Macroscopic u c g G R) (d : ConvexRows G)
    (p : Potential G V) (r : 0 < R) (h : HasDerivAt V F R) (b : BoundedTime G R) :
    Tested u F :=
  ⟨m.slices r,late_probes ((eventual_size r).mono fun _ e => m.boxes e)
    (corners_bounded p d r h b) (cross_limit p d r h)⟩

end
end Theory.LoopBounds
