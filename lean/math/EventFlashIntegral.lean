import math.EventArcContinuity

/-!
# Continuous light travel times and deflection angles

The endpoint radii are fixed. On any closed interval of impact
parameters that avoids a zero radial speed along the path, the two
integrals are continuous. The travel time has strict supporting
lines as a function of the angle, with slope the impact parameter.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Real Set intervalIntegral

variable {a s o u v : ℝ} {G : Exterior}

theorem below_arc (p : a < s) : Icc s o ⊆ Ioi a := fun _ b => p.trans_le b.1

theorem Clear.continuous (k : Clear G 1 v a) (h : a < s) (p : s ≤ o) (l : 0 ≤ v) :
    ContinuousOn (angle G s o) (Icc 0 v) ∧ ContinuousOn (travel G s o) (Icc 0 v) := by
  have j := k.joint (o:=o) h
  exact ⟨integrate_arc (f:=turnRate G) p l j.1,integrate_arc (f:=delayRate G) p l j.2⟩

theorem angle_strict (h : √G.h < s) (p : s < o) :
    StrictMonoOn (angle G s o) (Ico 0 (limit G)) := by
  intro u b v d w
  apply integral_lt_integral_of_continuousOn_of_le_of_exists_lt p
    ((Valid.clear b).turn.mono (below_arc h)) ((Valid.clear d).turn.mono (below_arc h))
  · exact fun _ q => (turn_strict (h.trans q.1) b d w).le
  · exact ⟨s,left_mem_Icc.mpr p.le,turn_strict h b d w⟩

theorem support (h : √G.h < s) (p : s < o) (b : Valid G u) (d : Valid G v) (w : u ≠ v) :
    u * (angle G s o v - angle G s o u) < travel G s o v - travel G s o u := by
  have z {x : ℝ} (l : Valid G x) :
      ContinuousOn (fun r => delayRate G x r-u*turnRate G x r) (Icc s o) :=
    (l.clear.delay.sub (continuousOn_const.mul l.clear.turn)).mono (below_arc h)
  have e {x : ℝ} (l : Valid G x) : (∫ r in s..o, delayRate G x r-u*turnRate G x r) =
      travel G s o x - u*angle G s o x := by
    rw [integral_sub (g:=fun r => u*turnRate G x r) ((l.clear.delay.mono (below_arc h)).intervalIntegrable_of_Icc p.le)
      (((continuousOn_const.mul l.clear.turn).mono (below_arc h)).intervalIntegrable_of_Icc p.le),
      integral_const_mul]
    rfl
  have m := integral_lt_integral_of_continuousOn_of_le_of_exists_lt p (z b) (z d)
    (fun _ q => (support_strict (h.trans q.1) b d w).le)
    ⟨s,left_mem_Icc.mpr p.le,support_strict h b d w⟩
  rw [e b,e d] at m
  linarith only [m]

end
end Theory.EventGeometry.Spherical.Optics
