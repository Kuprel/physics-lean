import math.EventSpanStable

/-!
# Positive margins on the finite branch tests

The lower rate used to control the first gap can be increased
slightly to give a strict margin. Both endpoints of the resulting
angle interval eventually lie in any prescribed open interval.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
noncomputable section
open Real Set Orbital Optics

open Filter Topology Sparse

variable {G : Exterior} {U : Factor G} {F : Flash G} {p : Pairs} {z : Extra} {j : ℕ} {a b t : ℝ}

theorem stronger (h : Recorded p U F 0) (e : Eligible p F) :
    ∃ t, 0 < t ∧ t < spinRatio F ∧ 2*cap (firstTurn p) t < 1+t := by
  obtain ⟨s,w,x,y⟩ := e
  obtain ⟨t,r,k⟩ := exists_between x
  have q : 0 < firstTurn p := h.portion_pos 0
  have v := w.trans r
  have m : cap (firstTurn p) t < cap (firstTurn p) s := by
    rw [cap,cap,div_lt_div_iff₀ (by positivity) (by positivity)]
    have u : 0 < 2*firstTurn p*((1-firstTurn p)^2 + firstTurn p ^ 2*s*t) := by positivity
    linarith only [mul_pos u (sub_pos.mpr r)]
  unfold branch at y
  exact ⟨t,v,k,by linarith only [m,y,r]⟩

def clear (g : Local) (j : ℕ) (t a b : ℝ) :=
  0 < j ∧ 0 < t ∧ t^2 < (compute g.1 j).bottom ∧
    2*cap (start g) t < 1+t ∧
      a < budgetAt g j ∧ budgetAt g j+precision (start g) t/j < b

theorem clear_imp {g : Local} (d : clear g j t a b) :
    permits g j t ∧ range g j t ⊆ Ioo a b :=
  ⟨⟨d.1,d.2.1,d.2.2.1,d.2.2.2.1.le⟩,
    fun _ w => ⟨d.2.2.2.2.1.trans w.1,w.2.trans_lt d.2.2.2.2.2⟩⟩

theorem margin (h : Recorded p U F 0) (e : Eligible p F)
    (v : missing U F ∈ Ioo a b) :
    ∃ t, ∀ᶠ j in atTop, clear (actual h j) j t a b := by
  obtain ⟨s,x,y,d⟩ := stronger h e
  have w := pow_lt_pow_left₀ y x.le (show 2 ≠ 0 by decide)
  have k : Tendsto (fun j => budgetAt (actual h j) j) atTop (𝓝 (missing U F)) :=
    converges h x y.le d.le (z:=read U F h.small 1) (fun _ => ⟨_,_,Normal.aligned_one,rfl⟩)
  have g := k.add (tendsto_const_div_atTop_nhds_zero_nat (precision (firstTurn p) s))
  rw [add_zero] at g
  refine ⟨s,?_⟩
  filter_upwards [eventually_gt_atTop 0,(bottom_limit h).eventually_const_lt w,
    k.eventually_const_lt v.1,g.eventually_lt_const v.2] with j n m i o using ⟨n,x,m,d,i,o⟩

theorem persists (h : Tracks U F p z j) (e : clear (packet p z j) j t a b) :
    ∀ᶠ g in 𝓝 (packet p z j), clear g j t a b := by
  obtain ⟨x,y,m,w,i,k⟩ := e
  have l : Tendsto id (𝓝 (packet p z j)) (𝓝 (packet p z j)) := tendsto_id
  have u := start_limit h.1 l
  have v : 0 < firstTurn p := h.1.portion_pos 0
  have n := (reading_limit h.1 j l.fst_nhds).bottom
  have r := (cap_limit u v y).const_mul 2
  have s := run_limit h l
  have d := s.add ((precise_limit u v y).div_const (j:ℝ))
  filter_upwards [n.eventually_const_lt m,r.eventually_lt_const w,s.eventually_const_lt i,
    d.eventually_lt_const k] with g z p q f using ⟨x,y,z,p,q,f⟩

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
