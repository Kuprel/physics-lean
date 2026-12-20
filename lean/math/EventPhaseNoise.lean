import math.EventFastPairs
import math.EventGateError

/-!
# A decision rule in log ratios

A common positive gain can vary arbitrarily from one pair to the
next. Independent log errors on the two entries enlarge the log
ratio uncertainty by a factor of two. Shrink the input interval
accordingly, then allow errors in the predicted measurements too.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey
noncomputable section
open Real Set Orbital Optics JacobiEvolution.Coupled

def logAt (t : ℝ) := -π*(1+2*cos t)
def passes (e : ℝ) (a b : Normal.PairRead) :=
  logAt (π/3)+2*e ≤ log (Normal.ratio a) ∧
  logAt 1.499+2*e < log (Normal.ratio b) ∧
  log (Normal.ratio b) ≤ logAt (0.481*π)-2*e

theorem increasing : StrictMonoOn logAt (Icc (0:ℝ) π) := by
  intro x a y b v
  unfold logAt
  linarith only [mul_lt_mul_of_pos_left (strictAntiOn_cos a b v) pi_pos]

variable {G : Exterior} {U : Factor G} {F : Flash G} {Q B M N : Mat}
  {a b c d : Normal.PairRead} {e δ : ℝ} {j : ℕ}

theorem logGate (h : U.small F) (o : Normal.Aligned Q) (j : ℕ) :
    log (Normal.ratio (U.counterPair F h Q (2*π) j)) = logAt (turn (pairs U F h 0) j) ∧
      turn (pairs U F h 0) j ∈ Ioo (0:ℝ) π := by
  have k := records U F h (d:=0) ⟨le_rfl,by positivity⟩
  have g := U.counter_phase F (δ:=2*π) ⟨by positivity,le_rfl⟩ j
  have r : turn (pairs U F h 0) j = √F.orbit.vertical * U.against F (2*π) j := by
    rw [(k.reads j).1,U.phase_against,Factor.turnAgainst,sub_self]
  rw [r,Factor.counterPair,Normal.ratio_eq (Normal.positive_pair _ _ _),log_exp,
    Normal.cosine_at _ o,U.vertical]
  exact ⟨rfl,g⟩

theorem infer (h : U.small F) (o : Normal.Aligned Q) (u : Normal.Aligned B)
    (p : Normal.Errors e (U.counterPair F h Q (2*π) 0) a)
    (q : Normal.Errors e (U.counterPair F h B (2*π) 3) b) (v : passes e a b) :
    3.1 < spinRatio F ∧ spinRatio F < 3.2 ∧ FastForecast U F h := by
  obtain ⟨l,m⟩ := logGate h o 0
  obtain ⟨k,n⟩ := logGate h u 3
  have x := abs_le.mp (p.log_ratio (Normal.positive_pair _ _ _))
  have y := abs_le.mp (q.log_ratio (Normal.positive_pair _ _ _))
  rw [l] at x
  rw [k] at y
  have p₀ : π/3 ∈ Icc (0:ℝ) π := ⟨by positivity,by linarith [pi_pos]⟩
  have p₁ : (1.499:ℝ) ∈ Icc (0:ℝ) π := ⟨by norm_num,by linarith [pi_gt_three]⟩
  have p₂ : 0.481*π ∈ Icc (0:ℝ) π := ⟨by positivity,by linarith [pi_pos]⟩
  apply quick_prediction h o u
  have g := records U F h (d:=0) ⟨le_rfl,by positivity⟩
  have w : 2*π ∈ Icc (0:ℝ) (2*π) := ⟨by positivity,le_rfl⟩
  rw [quickTrigger,unpack_counter,unpack_counter,(U.counter_read F h o w 0).1,
    (U.counter_read F h u w 3).1,sub_self,← (g.reads 0).1,← (g.reads 3).1]
  exact ⟨(increasing.le_iff_le p₀ (Ioo_subset_Icc_self m)).mp (by linarith only [v.1,x.2]),
    (increasing.lt_iff_lt p₁ (Ioo_subset_Icc_self n)).mp (by linarith only [v.2.1,y.2]),
    (increasing.le_iff_le (Ioo_subset_Icc_self n) p₂).mp (by linarith only [v.2.2,y.1])⟩

private theorem disturbed {X Y C D : ℝ} (m : 0 < X) (n : 0 < Y)
    (g : 0 < C) (j : 0 < D) (w : 391*Y < X)
    (k : -(2*e) ≤ log C - log X) (r : log D - log Y ≤ 2*e) :
    391*exp (-4*e)*D < C := by
  rw [← log_lt_log_iff (mul_pos (by norm_num) n) m,log_mul (by norm_num) n.ne'] at w
  rw [← log_lt_log_iff (by positivity) g,log_mul (by positivity) j.ne',
    log_mul (by norm_num) (exp_pos _).ne',log_exp]
  linarith only [k,r,w]

theorem repeatable (h : U.small F) (z : FastForecast U F h)
    (v : δ ∈ Icc (0:ℝ) (2*π)) (l : 3 ≤ j) (o : Normal.Aligned M) (u : Normal.Aligned N)
    (p : Normal.Errors e (U.coPair F h M δ j) c)
    (q : Normal.Errors e (U.counterPair F h N δ j) d) :
    391*exp (-4*e)*Normal.ratio d < Normal.ratio c := by
  have x := abs_le.mp (p.log_ratio (Normal.positive_pair _ _ _))
  have y := abs_le.mp (q.log_ratio (Normal.positive_pair _ _ _))
  have m : 0 < Normal.ratio (U.coPair F h M δ j) := by
    obtain ⟨a,b⟩ := Normal.positive_pair (U.site F h) M (U.withMotion F δ j)
    exact div_pos b a
  have n : 0 < Normal.ratio (U.counterPair F h N δ j) := by
    obtain ⟨a,b⟩ := Normal.positive_pair (U.site F h) N (U.against F δ j)
    exact div_pos b a
  have A : 0 < Normal.ratio c := div_pos p.2.1 p.1
  have D : 0 < Normal.ratio d := div_pos q.2.1 q.1
  exact disturbed m n A D (z δ v j l M N o u).1 x.1 y.2

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey
