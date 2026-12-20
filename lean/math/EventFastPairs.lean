import math.EventPhaseEarly

/-!
# A fourth-gap forecast and an analytic example

Use only the first and fourth ratios. Absolute calibration of
one pair supplies the additional probability prediction.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey
noncomputable section
open Real Set Orbital Optics JacobiEvolution.Coupled

variable {G : Exterior} {U : Factor G} {F : Flash G} {Q B : Mat}

def quickTrigger (x y : ℝ) :=
  π/3 ≤ readRatio x ∧ 1.499 < readRatio y ∧ readRatio y ≤ 0.481*π

def FastForecast (U : Factor G) (F : Flash G) (h : U.small F) :=
  ∀ δ ∈ Icc (0:ℝ) (2*π), ∀ n ≥ 3,
  ∀ M N, Normal.Aligned M → Normal.Aligned N →
    391*Normal.ratio (U.counterPair F h N δ n) < Normal.ratio (U.coPair F h M δ n) ∧
    (F.orbit.vertical ≤ 0.001 →
      (U.coPair F h M δ n).1 < 0.06 ∧ 0.98 < (U.counterPair F h N δ n).1)

theorem quick_prediction (h : U.small F) (o : Normal.Aligned Q) (u : Normal.Aligned B)
    (a : quickTrigger (Normal.ratio (U.counterPair F h Q (2*π) 0))
      (Normal.ratio (U.counterPair F h B (2*π) 3))) :
    3.1 < spinRatio F ∧ spinRatio F < 3.2 ∧ FastForecast U F h := by
  have k := records U F h (d:=0) ⟨le_rfl,by positivity⟩
  have c : 2*π ∈ Icc (0:ℝ) (2*π) := ⟨by positivity,le_rfl⟩
  rw [quickTrigger,unpack_counter,unpack_counter,
    (U.counter_read F h o c 0).1,(U.counter_read F h u c 3).1,sub_self,
    ← (k.reads 0).1,← (k.reads 3).1] at a
  obtain ⟨m,n,w⟩ := k.quick a
  exact ⟨m,n,fun _ e _ l _ _ i r =>
    ⟨w.fold h e i r l,fun v => w.chances h v e i r l⟩⟩

theorem fast_activated (e : Clocks.Target U F) (s : 6 ≤ F.s)
    {p : Pairs} (k : Recorded p U F 0) : early p := by
  have m : 2*π-0 ∈ Icc (0:ℝ) (2*π) := by rw [sub_zero]; exact ⟨by positivity,le_rfl⟩
  have a : (180/7:ℝ)*F.width ≤ ((3:ℕ):ℝ) := by
    rw [Flash.width,e.receiver]
    push_cast
    linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<6) s]
  have l := (e.windows m a).2.2.1
  rw [U.phase_against,Factor.turnAgainst,sub_sub_cancel,← (k.reads 3).1] at l
  refine ⟨(e.activated s k).1.1,l,?_⟩
  linarith only [k.below 3,pi_pos,mul_lt_mul_of_pos_right e.relative_speed.1 (k.phase_pos 3)]

theorem fast_realized :
    let h := Halo.factor.allows Halo.dominant Halo.pulse
    let x := Halo.factor.counterPair Halo.pulse h 1 (2*π) 0
    let y := Halo.factor.counterPair Halo.pulse h 1 (2*π) 3
    quickTrigger (Normal.ratio x) (Normal.ratio y) ∧ Normal.strength x ≤ 0.001 ∧
      FastForecast Halo.factor Halo.pulse h := by
  let h := Halo.factor.allows Halo.dominant Halo.pulse
  have g := records Halo.factor Halo.pulse h (d:=0) ⟨le_rfl,by positivity⟩
  obtain ⟨_,b⟩ := Halo.sample.activated le_rfl g
  have a := fast_activated Halo.sample le_rfl g
  dsimp only
  have q : quickTrigger (Normal.ratio (Halo.factor.counterPair Halo.pulse h 1 (2*π) 0))
      (Normal.ratio (Halo.factor.counterPair Halo.pulse h 1 (2*π) 3)) := by
    rw [quickTrigger,unpack_counter,unpack_counter]
    simpa only [early,turn,pairs,sub_zero] using a
  exact ⟨q,by simpa only [pairs,sub_zero] using b,
    (quick_prediction h Normal.aligned_one Normal.aligned_one q).2.2⟩

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey
