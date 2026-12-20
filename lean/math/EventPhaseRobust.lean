import math.EventPhaseMargins

/-!
# Four measured inputs, with calibration and precision separated

There are two measured entries in each of two input pairs, and
two new pairs in the prediction. Each pair can have its own common
gain. The example passes even if all residual errors are maximal.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey
noncomputable section
open Real Set Orbital Optics JacobiEvolution.Coupled

variable {G : Exterior} {U : Factor G} {F : Flash G} {Q B M N : Mat}
  {a b c d : Normal.PairRead} {δ : ℝ} {j : ℕ}

theorem safe (h : U.small F) (o : Normal.Aligned Q) (u : Normal.Aligned B)
    (p : Normal.Errors 0.0003 (U.counterPair F h Q (2*π) 0) a)
    (q : Normal.Errors 0.0003 (U.counterPair F h B (2*π) 3) b)
    (z : Clocks.Target U F) (s : 6 ≤ F.s) : passes 0.0003 a b := by
  have r := abs_le.mp (p.log_ratio (Normal.positive_pair _ _ _))
  have l := abs_le.mp (q.log_ratio (Normal.positive_pair _ _ _))
  rw [(logGate h o 0).1] at r
  rw [(logGate h u 3).1] at l
  obtain ⟨v,w,x⟩ := margins z s (records U F h (d:=0) ⟨le_rfl,by positivity⟩)
  unfold passes
  refine ⟨?_,?_,?_⟩ <;> linarith only [v,w,x,r.1,l.1,l.2]

theorem protected_test (h : U.small F) (o : Normal.Aligned Q) (u : Normal.Aligned B)
    (p : Normal.Errors 0.0003 (U.counterPair F h Q (2*π) 0) a)
    (q : Normal.Errors 0.0003 (U.counterPair F h B (2*π) 3) b)
    (t : passes 0.0003 a b)
    (v : δ ∈ Icc (0:ℝ) (2*π)) (l : 3 ≤ j) (i : Normal.Aligned M) (m : Normal.Aligned N)
    (r : Normal.Errors 0.0003 (U.coPair F h M δ j) c)
    (y : Normal.Errors 0.0003 (U.counterPair F h N δ j) d) :
    390*Normal.ratio d < Normal.ratio c := by
  have z := (infer h o u p q t).2.2
  have k : 390 ≤ 391*exp (-4*0.0003) := by
    linarith only [add_one_le_exp (-4*0.0003)]
  exact (mul_le_mul_of_nonneg_right k (div_pos y.2.1 y.1).le).trans_lt
    (repeatable h z v l i m r y)

theorem halo_safe
    (p : Normal.Errors 0.0003
      (Halo.factor.counterPair Halo.pulse (Halo.factor.allows Halo.dominant Halo.pulse) 1 (2*π) 0) a)
    (q : Normal.Errors 0.0003
      (Halo.factor.counterPair Halo.pulse (Halo.factor.allows Halo.dominant Halo.pulse) 1 (2*π) 3) b) :
    passes 0.0003 a b :=
  safe _ Normal.aligned_one Normal.aligned_one p q Halo.sample le_rfl

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey
