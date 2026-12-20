import math.EventPhaseContrast

/-!
# Two observable consequences of the phase window

The ratio test needs no common calibration between any two gates.
One absolute pair also fixes the oscillation strength, in which
case the reference probability itself can be predicted.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey
noncomputable section
open Real Set Orbital Optics JacobiEvolution.Coupled

private theorem faint {v t : ℝ} (c : 0 < v) (k : v ≤ 0.001)
    (a : 2.86 < √v*t) (b : √v*t < 3) : Normal.signal v t < 0.06 := by
  have m := sin_sq_le_sq (x:=π-√v*t)
  rw [sin_pi_sub] at m
  have z : sin (√v*t)^2 ≤ 0.282^2 :=
    m.trans (pow_le_pow_left₀ (by linarith only [b,pi_gt_d4])
      (by linarith only [a,pi_lt_d4]) 2)
  have l : 0.92 ≤ v+(1-v)*(1-sin (√v*t)^2) := by
    linarith only [z,mul_nonneg c.le (sq_nonneg (sin (√v*t)))]
  have u : v+(1-v)*(1-sin (√v*t)^2) ≤ 1 := by
    linarith only [mul_nonneg (show 0 ≤ 1-v by linarith only [k]) (sq_nonneg (sin (√v*t)))]
  rw [Normal.signal,sin_pi_div_two_sub,cos_sq']
  apply (Normal.exponential (a:=2.88) (b:=4) (L:=0) _ _ (by norm_num)
    (by norm_num) (by norm_num) (H:=0.06) (by norm_num)).2
  · linarith only [mul_le_mul pi_gt_d4.le l (by norm_num) pi_pos.le]
  · linarith only [mul_le_mul_of_nonneg_left u pi_pos.le,pi_lt_d4]

private theorem strong {v t : ℝ} (c : 0 < v) (k : v ≤ 0.001)
    (a : 1.499 < √v*t) (b : √v*t < 1.55) : 0.98 < Normal.signal v t := by
  have z : sin (π/2-√v*t)^2 ≤ 0.072^2 :=
    sin_sq_le_sq.trans (pow_le_pow_left₀ (by linarith only [b,pi_gt_d4])
      (by linarith only [a,pi_lt_d4]) 2)
  have p : π*(v+(1-v)*sin (π/2-√v*t)^2) < 0.02 := by
    have h := mul_nonneg c.le (sq_nonneg (sin (π/2-√v*t)))
    have q : v+(1-v)*sin (π/2-√v*t)^2 ≤ 0.0062 := by linarith only [k,h,z]
    linarith only [mul_le_mul_of_nonneg_left q pi_pos.le,pi_lt_d4]
  unfold Normal.signal
  exact lt_of_lt_of_le (by linarith only [p]) (add_one_le_exp _)

private theorem negative {x : ℝ} (p : 2.86 < x) (q : x < 3) : cos x < -0.95 := by
  have b := sin_sq_le_sq (x:=π-x)
  rw [sin_pi_sub] at b
  have k := b.trans (pow_le_pow_left₀ (by linarith only [q,pi_gt_d4])
    (show π-x ≤ 0.282 by linarith only [p,pi_lt_d4]) 2)
  have c := strictAntiOn_cos
    (show π/2 ∈ Icc (0:ℝ) π from ⟨by positivity,by linarith only [pi_pos]⟩)
    (show x ∈ Icc (0:ℝ) π from ⟨by linarith,by linarith [pi_gt_d4]⟩)
    (by linarith [pi_lt_d4])
  rw [cos_pi_div_two] at c
  by_contra! e
  have l := pow_le_pow_left₀ (neg_nonneg.mpr c.le) (show -cos x ≤ 0.95 by linarith) 2
  linarith only [k,l,sin_sq_add_cos_sq x]

variable {G : Exterior} {U : Factor G} {F : Flash G} {δ : ℝ} {Q B : Mat} {n j : ℕ}

theorem Window.ratios (w : Window U F j) (h : U.small F)
    (a : δ ∈ Icc (0:ℝ) (2*π)) (o : Normal.Aligned Q) (u : Normal.Aligned B) (b : j ≤ n) :
    exp (0.9*π) < Normal.ratio (U.coPair F h Q δ n) ∧
    Normal.ratio (U.counterPair F h B δ n) < exp (-π) := by
  obtain ⟨c,d,k,l⟩ := w δ a n b
  rw [Factor.coPair,Factor.counterPair,Normal.ratio_eq (Normal.positive_pair _ _ _),
    Normal.ratio_eq (Normal.positive_pair _ _ _),Normal.cosine_at _ o,Normal.cosine_at _ u,
    U.vertical,exp_lt_exp,exp_lt_exp]
  have t := negative c d
  have g := cos_pos_of_mem_Ioo (show √F.orbit.vertical * U.against F δ n ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],by linarith [pi_gt_d4]⟩)
  exact ⟨by linarith only [mul_lt_mul_of_pos_left t pi_pos],
    by linarith only [mul_pos pi_pos g]⟩

theorem Window.chances (w : Window U F j) (h : U.small F)
    (v : F.orbit.vertical ≤ 0.001)
    (a : δ ∈ Icc (0:ℝ) (2*π)) (o : Normal.Aligned Q) (u : Normal.Aligned B) (b : j ≤ n) :
    (U.coPair F h Q δ n).1 < 0.06 ∧ 0.98 < (U.counterPair F h B δ n).1 := by
  obtain ⟨c,d,k,l⟩ := w δ a n b
  have r : 0 < F.orbit.vertical := div_pos F.orbit.ha F.orbit.positive
  simp only [Factor.coPair,Factor.counterPair,Normal.gatePair,Normal.pair]
  rw [Normal.read_signal _ o,Normal.read_signal _ u,U.vertical]
  exact ⟨faint r v c d,strong r v k l⟩

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey
