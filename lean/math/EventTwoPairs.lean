import math.EventPhaseRealization

/-!
# A finite directional prediction from two ratios

Compare pairs at gates 0 and 9 against the orbit, starting at the
radial front. The independent variables are two ratios. For the
predicted comparison the two probe orientations and gains need
not equal those in the input. The reference probability version
requires one calibrated input pair.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey
noncomputable section
open Real Set Orbital Optics JacobiEvolution.Coupled

def readRatio (r : ℝ) := arccos ((-log r/π-1)/2)
def trigger (x y : ℝ) := π/3 ≤ readRatio x ∧ 1.499 < readRatio y ∧ readRatio y ≤ 0.482*π

theorem unpack {p : Normal.PairRead} (k : 0 < p.1 ∧ 0 < p.2) :
    readRatio (Normal.ratio p) = Normal.phase p := by
  rw [readRatio,Normal.ratio_eq k,log_exp,Normal.phase]
  congr 1
  field_simp
  ring

theorem gain (x y : Normal.PairRead) {g j : ℝ} (a : 0 < g) (b : 0 < j) :
    trigger (Normal.ratio (g*x.1,g*x.2)) (Normal.ratio (j*y.1,j*y.2)) ↔
      trigger (Normal.ratio x) (Normal.ratio y) := by
  rw [Normal.cancel x a,Normal.cancel y b]

private theorem numerical : 391 < exp (1.9*π) := by
  let t := (1.9*π-6)/4
  have d : 0.9922125 ≤ exp t :=
    le_trans (by unfold t; linarith only [pi_gt_d4]) (add_one_le_exp t)
  have x := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 6
  have y := pow_le_pow_left₀ (by norm_num) d 4
  have m := mul_le_mul x y (by positivity) (by positivity)
  rw [← exp_natCast_mul,← exp_natCast_mul,← exp_add,show
    (↑(6:ℕ):ℝ)*1+(↑(4:ℕ):ℝ)*t = 1.9*π by unfold t; norm_num; ring] at m
  exact lt_of_lt_of_le (by norm_num) m

variable {G : Exterior} {U : Factor G} {F : Flash G} {Q B : Mat}

theorem unpack_counter (h : U.small F) (Q : Mat) (δ : ℝ) (j : ℕ) :
    readRatio (Normal.ratio (U.counterPair F h Q δ j)) =
      Normal.phase (U.counterPair F h Q δ j) :=
  unpack (Normal.positive_pair _ _ _)

theorem Window.fold {j : ℕ} (w : Window U F j) (h : U.small F)
    {δ : ℝ} {n : ℕ} (a : δ ∈ Icc (0:ℝ) (2*π))
    (o : Normal.Aligned Q) (u : Normal.Aligned B) (b : j ≤ n) :
    391 * Normal.ratio (U.counterPair F h B δ n) < Normal.ratio (U.coPair F h Q δ n) := by
  obtain ⟨x,y⟩ := w.ratios h a o u b
  have c := mul_lt_mul_of_pos_left y (by norm_num : (0:ℝ) < 391)
  apply c.trans
  have k := mul_lt_mul_of_pos_right numerical (exp_pos (-π))
  rw [← exp_add,show 1.9*π + -π = 0.9*π by ring] at k
  exact k.trans x

def Forecast (U : Factor G) (F : Flash G) (h : U.small F) :=
  ∀ δ ∈ Icc (0:ℝ) (2*π), ∀ n ≥ 9,
  ∀ M N, Normal.Aligned M → Normal.Aligned N →
    391*Normal.ratio (U.counterPair F h N δ n) < Normal.ratio (U.coPair F h M δ n) ∧
    (F.orbit.vertical ≤ 0.001 →
      (U.coPair F h M δ n).1 < 0.06 ∧ 0.98 < (U.counterPair F h N δ n).1)

theorem prediction (h : U.small F) (o : Normal.Aligned Q) (u : Normal.Aligned B)
    (a : trigger (Normal.ratio (U.counterPair F h Q (2*π) 0))
      (Normal.ratio (U.counterPair F h B (2*π) 9))) :
    3.099 < spinRatio F ∧ spinRatio F < 3.2 ∧ Forecast U F h := by
  have k := records U F h (d:=0) ⟨le_rfl,by positivity⟩
  have c : 2*π ∈ Icc (0:ℝ) (2*π) := ⟨by positivity,le_rfl⟩
  rw [trigger,unpack_counter,unpack_counter,
    (U.counter_read F h o c 0).1,(U.counter_read F h u c 9).1,sub_self,
    ← (k.reads 0).1,← (k.reads 9).1] at a
  obtain ⟨m,n,w⟩ := k.pair_test a
  exact ⟨m,n,fun _ e _ l _ _ i r =>
    ⟨w.fold h e i r l,fun v => w.chances h v e i r l⟩⟩

theorem realized :
    let h := Halo.factor.allows Halo.dominant Halo.pulse
    let x := Halo.factor.counterPair Halo.pulse h 1 (2*π) 0
    let y := Halo.factor.counterPair Halo.pulse h 1 (2*π) 9
    trigger (Normal.ratio x) (Normal.ratio y) ∧ Normal.strength x ≤ 0.001 ∧
      Forecast Halo.factor Halo.pulse h := by
  let h := Halo.factor.allows Halo.dominant Halo.pulse
  have g := records Halo.factor Halo.pulse h (d:=0) ⟨le_rfl,by positivity⟩
  obtain ⟨a,b⟩ := Halo.sample.activated le_rfl g
  dsimp only
  have q : trigger (Normal.ratio (Halo.factor.counterPair Halo.pulse h 1 (2*π) 0))
      (Normal.ratio (Halo.factor.counterPair Halo.pulse h 1 (2*π) 9)) := by
    rw [trigger,unpack_counter,unpack_counter]
    simpa only [twoGaps,turn,pairs,sub_zero] using a
  exact ⟨q,by simpa only [pairs,sub_zero] using b,
    (prediction h Normal.aligned_one Normal.aligned_one q).2.2⟩

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey
