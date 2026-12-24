import math.EventGateWindow
import math.EventFlashExample

/-!
# A finite comparison of four probabilities

No table, time, orbit radius, mass, viewing angle or infinite series of gates is needed. The only
energy condition is `Factor.small`, a mild pressure bound at the orbit. The two ratios tolerate any
unknown positive gain common to the two entries of their own gate.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Set Orbital Optics JacobiEvolution Coupled

namespace Normal

def ratio (p : PairRead) := p.2/p.1

theorem cancel (p : PairRead) {g : ℝ} (b : 0 < g) :
    ratio (g*p.1,g*p.2) = ratio p :=
  mul_div_mul_left _ _ b.ne'

theorem positive_pair (S : Site) (Q : Mat) (t : ℝ) :
    0 < (gatePair S Q t).1 ∧ 0 < (gatePair S Q t).2 := by
  simp only [gatePair,pair,target,Full.sample_eq,encode]
  exact ⟨exp_pos _,exp_pos _⟩

theorem ratio_eq {p : PairRead} (k : 0 < p.1 ∧ 0 < p.2) :
    ratio p = exp (-π*(1+2*cosine p)) := by
  have e : -π*(1+2*cosine p) = log p.2-log p.1 := by
    rw [cosine,response,Relational.cost,Relational.cost]
    field_simp
    ring
  rw [e,exp_sub,exp_log k.1,exp_log k.2,ratio]

theorem ratio_test (S : Site) {Q : Mat} (o : Aligned Q) (t c : ℝ) :
    ratio (gatePair S Q t) < exp (-π*(1+2*c)) ↔ c < cos (√S.vertical*t) := by
  rw [ratio_eq (positive_pair S Q t),cosine_at S o,exp_lt_exp,
    neg_mul,neg_mul,neg_lt_neg_iff,mul_lt_mul_iff_right₀ pi_pos]
  constructor <;> intro e <;> linarith only [e]

end Normal

namespace Radial.Factor
variable {G : Exterior} (U : Factor G) (F : Flash G) (h : U.small F)
    {Q B : Mat} {δ : ℝ} {n j : ℕ}

theorem trigger (d : δ ∈ Icc (0:ℝ) (2*π)) (o : Normal.Aligned Q) (j : ℕ) :
    Normal.ratio (U.counterPair F h Q δ j) < exp (-2*π) ↔ U.turnAgainst F δ j < π/3 := by
  have w := U.counter_phase F d j
  rw [U.phase_against] at w
  rw [counterPair,show -2*π = -π*(1+2*(1/2)) by ring,Normal.ratio_test _ o,
    U.vertical,U.phase_against,← cos_pi_div_three]
  exact (strictAntiOn_cos.lt_iff_gt
    (show π/3 ∈ Icc (0:ℝ) π from ⟨by positivity,by linarith only [pi_pos]⟩)
    ⟨w.1.le,w.2.le⟩)

theorem four (d : δ ∈ Icc (0:ℝ) (2*π)) (o : Normal.Aligned Q) (a : Normal.Aligned B)
    (k : 2*n+5 ≤ j)
    (v : Normal.ratio (U.counterPair F h Q δ j) < exp (-2*π)) :
    Normal.ratio (U.coPair F h B δ n) < exp (-π) := by
  have z := (U.trigger F h d o j).mp v
  have w := U.earlier F d k (by linarith only [z,pi_pos])
  have p : U.turnWith F δ n < π/2 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ π-U.turnAgainst F δ j by linarith only [z,pi_pos])
    linarith only [w,mul_lt_mul_of_pos_left z pi_pos]
  have g : 0 < U.turnWith F δ n := by
    rw [← U.phase_with]
    exact mul_pos (sqrt_pos.mpr (div_pos F.orbit.ha F.orbit.positive)) (((U.delays F d).1.1 n).1)
  have b := (Normal.ratio_test (U.site F h) a (U.withMotion F δ n) 0)
  rw [mul_zero,add_zero,mul_one,U.vertical,U.phase_with] at b
  exact b.mpr (cos_pos_of_mem_Ioo ⟨by linarith only [g,pi_pos],p⟩)

theorem common_trigger (d : δ ∈ Icc (0:ℝ) (2*π)) (o : Normal.Aligned Q)
    (r : 25*G.A F.x ≤ G.A G.p) (j : ℕ) :
    Normal.ratio (U.counterPair F h Q δ j) < exp (-2*π) := by
  rw [U.trigger F h d o,← U.phase_against]
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left (((U.delays F d).2.1 j).2)
    (sqrt_pos.mpr (div_pos F.orbit.ha F.orbit.positive)))
  have z := sqrt_le_sqrt r
  rw [sqrt_mul (by norm_num),show √(25:ℝ) = 5 by norm_num] at z
  have e : 5*F.ω ≤ √(G.A G.p) := z
  have p := F.omega_pos
  change √F.orbit.vertical * F.shorter ≤ π/3
  rw [F.oscillator,Flash.shorter,← mul_assoc,div_mul_cancel₀ _ F.clock_pos.ne',
    ← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left e pi_pos.le]

end Radial.Factor
end
end Theory.EventGeometry.Spherical
