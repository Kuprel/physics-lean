import math.EventOmittedPhase

/-!
# An independent test in raw probabilities

For a fresh normal probe triggered by consecutive arrivals in one
direction, compare the unshifted preparation with the negative
position output. The result holds for every allowed completion
of the survey, including unknown matter inside the photon sphere.
-/
namespace Theory.EventGeometry.Spherical.Radial.Clocks
noncomputable section
open Real Set Filter Topology Orbital Optics JacobiEvolution.Coupled

private theorem faint {v t : ℝ} (k : v = 1/1200)
    (a : 2.86 < √v*t) (b : √v*t < 3) : Normal.signal v t < 0.06 := by
  have m := sin_sq_le_sq (x:=π-√v*t)
  rw [sin_pi_sub] at m
  have z : sin (√v*t)^2 ≤ 0.282^2 :=
    m.trans (pow_le_pow_left₀ (by linarith only [b,pi_gt_d4])
      (by linarith only [a,pi_lt_d4]) 2)
  have l : 0.92 ≤ v+(1-v)*(1-sin (√v*t)^2) := by
    rw [k] at z ⊢; linarith only [z]
  have u : v+(1-v)*(1-sin (√v*t)^2) ≤ 1 := by
    linarith only [mul_nonneg (show 0 ≤ 1-v by linarith only [k]) (sq_nonneg (sin (√v*t)))]
  rw [Normal.signal,sin_pi_div_two_sub,cos_sq']
  apply (Normal.exponential (a:=2.88) (b:=4) (L:=0) _ _ (by norm_num)
    (by norm_num) (by norm_num) (H:=0.06) (by norm_num)).2
  · linarith only [mul_le_mul pi_gt_d4.le l (by norm_num) pi_pos.le]
  · linarith only [mul_le_mul_of_nonneg_left u pi_pos.le,pi_lt_d4]

private theorem strong {v t : ℝ} (k : v = 1/1200)
    (a : 1.499 < √v*t) (b : √v*t < 1.55) : 0.98 < Normal.signal v t := by
  have z : sin (π/2-√v*t)^2 ≤ 0.072^2 :=
    sin_sq_le_sq.trans (pow_le_pow_left₀ (by linarith only [b,pi_gt_d4])
      (by linarith only [a,pi_lt_d4]) 2)
  have p : π*(v+(1-v)*sin (π/2-√v*t)^2) < 0.02 := by
    have h := mul_le_mul_of_nonneg_left z (show 0 ≤ 1-v by linarith only [k])
    have q : v+(1-v)*sin (π/2-√v*t)^2 ≤ 0.0061 := by linarith only [k,h]
    linarith only [mul_le_mul_of_nonneg_left q pi_pos.le,pi_lt_d4]
  unfold Normal.signal
  exact lt_of_lt_of_le (by linarith only [p]) (add_one_le_exp _)

variable {I : Type*} {P : I → Snapshot} {G : Exterior} {U : Factor G} {F : Flash G}

def gate (U : Factor G) (F : Flash G) (n : U.Dominant) (Q : Mat) (t : ℝ) :=
  Normal.target (Full.sample ((U.site F (U.allows n F)).experiment Q) t)

def Test (U : Factor G) (F : Flash G) (n : U.Dominant) :=
  ∀ δ ∈ Icc (0:ℝ) (2*π), ∀ Q, Normal.Aligned Q → ∀ j ≥ 3,
    gate U F n Q (U.withMotion F δ j) < 0.06 ∧ 0.98 < gate U F n Q (U.against F δ j)

theorem Target.bands (h : Target U F) {δ : ℝ} {Q : Mat} {j : ℕ}
    (p : δ ∈ Icc 0 (2*π)) (q : Normal.Aligned Q) (b : (180/7:ℝ)*F.width ≤ j) :
    gate U F h.energy Q (U.withMotion F δ j) < 0.06 ∧
      0.98 < gate U F h.energy Q (U.against F δ j) := by
  obtain ⟨u,v,w,z⟩ := h.windows p b
  rw [gate,gate,Normal.read_signal _ q,Normal.read_signal _ q,U.vertical]
  exact ⟨faint h.tide u v,strong h.tide w z⟩

def Late (U : Factor G) (F : Flash G) (n : U.Dominant) :=
  ∀ᶠ j in atTop, ∀ δ ∈ Icc (0:ℝ) (2*π), ∀ Q, Normal.Aligned Q →
    gate U F n Q (U.withMotion F δ j) < 0.06 ∧ 0.98 < gate U F n Q (U.against F δ j)

theorem Target.late (h : Target U F) : Late U F h.energy := by
  unfold Late
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((180/7:ℝ)*F.width))] with j b
  exact fun _ p _ q => h.bands p q b

theorem Target.raw (h : Target U F) (w : 6 ≤ F.s) : Test U F h.energy := by
  intro δ p Q q j b
  apply h.bands p q
  rw [Flash.width,h.receiver]
  have k : (3:ℝ) ≤ j := by exact_mod_cast b
  linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<6) w,k]

theorem Survey.prediction (f : Survey P U) (m : Isolated U) (k : benchmark P)
    (x : F.x = 400) (w : 6 ≤ F.s) : Test U F m.energy :=
  (f.target m k x).raw w

theorem halo :
    ∃ (P : Index Halo.model.p 400 → Snapshot) (_ : Survey P Halo.factor),
      (∀ i, position P i ≠ 400) ∧ benchmark P ∧ Test Halo.factor Halo.pulse Halo.dominant ∧
      ∀ (H : Exterior) (V : Factor H) (n : Isolated V) (_ : Survey P V)
        (B : Flash H), B.x = 400 → 6 ≤ B.s → Test V B n.energy := by
  obtain ⟨T,f,w,_⟩ := Halo.omitted
  have a : Halo.model.p ≤ 400 := by norm_num [Halo.model]
  have k : benchmark T := by
    rw [benchmark,(f.derivatives Halo.admissible a).1,(f.derivatives Halo.admissible a).2,
      f.scale_at Halo.admissible a]
    norm_num [Halo.model,Halo.factor,Halo.d,Halo.e,Halo.f,Halo.a,Exterior.Q]
  exact ⟨T,f,w,k,f.prediction Halo.admissible k Halo.parameters.1 le_rfl,
    fun _ _ n g _ x b => g.prediction n k x b⟩

end
end Theory.EventGeometry.Spherical.Radial.Clocks
