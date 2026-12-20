import math.EventCertifiedReading
import math.EventAreaExample

/-!
# One sufficient log-error budget for the two predictions

These constants are sufficient, not necessary. All hypotheses
apart from the actual error model involve the measured table and
its candidate solution, with no true time or orbital radius.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Orbital JacobiEvolution.Coupled Set
open scoped Matrix.Norms.Operator

namespace Trial

def allowance : ℝ := 0.0000000000001

structure Limits (T : Trial) : Prop where
  slope : 0.00056 ≤ T.U.mid
  separation : 0.000035 ≤ T.s
  gain : 1.4 ≤ T.r
  block : ‖T.data.1.A‖ ≤ 1.05
  rotation : ‖T.W‖ ≤ 0.15
  tide : ‖T.U.force‖ ≤ 0.03
  spin_residual : ‖Full.spinResidual T.data T.W‖ ≤ 0.00000000000001
  tide_residual : ‖Full.tideResidual T.data T.W T.U.force‖ ≤ 0.00000000000001

variable {T : Trial}

theorem radius_bound : 0 ≤ logRadius allowance ∧ logRadius allowance ≤ 0.0000000000001 := by
  unfold logRadius allowance
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ pi_pos]
  linarith only [pi_gt_three]

theorem Limits.safe (l : T.Limits) : T.Safe (logRadius allowance) := by
  exact ⟨by linarith only [l.separation,radius_bound.2],by linarith only [l.gain,radius_bound.2]⟩

theorem Limits.cost_le (l : T.Limits) : T.cost (logRadius allowance) ≤ 0.0000000103 := by
  let e := logRadius allowance
  have n : 0 ≤ e := radius_bound.1
  have k : e ≤ 0.0000000000001 := radius_bound.2
  have p := sub_pos.mpr l.safe.1
  have q := sub_pos.mpr l.safe.2
  have z : Full.spinBudget T.data T.W T.s e ≤ 0.00000000686 := by
    rw [Full.spinBudget,div_le_iff₀ p]
    have b := mul_le_mul k (add_le_add (le_refl (1:ℝ)) l.rotation) (by positivity)
      (by norm_num)
    linarith only [b,k,l.spin_residual,l.separation]
  have pos : 0 ≤ Full.spinBudget T.data T.W T.s e := by
    unfold Full.spinBudget
    exact div_nonneg (by positivity) p.le
  have y := mul_le_mul (add_le_add l.block k) z pos (by norm_num)
  have b : 2*‖T.W‖+1+‖T.U.force‖ ≤ 1.33 := by linarith only [l.rotation,l.tide]
  have a := mul_le_mul k b (by positivity) (by norm_num)
  change T.cost e ≤ _
  rw [cost,Full.tideBudget,div_le_iff₀ q]
  linarith only [l.gain,l.tide_residual,y,a,k]

theorem Limits.forty (l : T.Limits) :
    T.Certifies (Window.around Forty.err T.U.mid T.U.q) allowance := by
  have p : 0 ≤ allowance := by norm_num [allowance]
  refine ⟨p,l.safe,T.encloses_relative (T.cost_nonneg l.safe p) ?_⟩
  rw [Forty.err]
  linarith only [l.slope,l.cost_le]

end Trial

namespace Fits
variable {E : Type*} {P : E → Snapshot} {G : Exterior} (f : Fits P G)
    {u i v w j z : E}

include f in
theorem covers_record {W : Window} {c : Reading W} (k : c.Matches (P i)) :
    W.Covers (P i) := by
  obtain ⟨_,d⟩ := f.seen i
  exact (c.valid k d).2

include f in
theorem area_from_tables (n : G.Dominant)
    {x : Reading Forty.first.mid} {y : Reading Forty.second.mid}
    (a : x.Matches (P i)) (b : y.Matches (P j)) :
    4*π*3.958 < G.area ∧ G.area < 4*π*4.000641 :=
  f.forty_area n (f.covers_record a) (f.covers_record b)

theorem light_from_tables
    {d₁ : Reading Forty.first.left} {d₂ : Reading Forty.first.mid}
    {d₃ : Reading Forty.first.right} {d₄ : Reading Forty.second.left}
    {d₅ : Reading Forty.second.mid} {d₆ : Reading Forty.second.right}
    (h₁ : d₁.Matches (P u)) (h₂ : d₂.Matches (P i)) (h₃ : d₃.Matches (P v))
    (h₄ : d₄.Matches (P w)) (h₅ : d₅.Matches (P j)) (h₆ : d₆.Matches (P z))
    (d : Forty.source.Holds (f.signal i)) :
    ∃ (axis : Sky) (α : ℝ), α ∈ Ioo (0:ℝ) (π/2) ∧ sin α^2 = f.signal j ∧
      (∀ y, f.sees j y ↔ cos α ≤ axis.dot y) ∧
      21.50 < degrees α ∧ degrees α < 22.94 :=
  f.forty_ppm ⟨f.covers_record h₁,f.covers_record h₂,f.covers_record h₃⟩
    ⟨f.covers_record h₄,f.covers_record h₅,f.covers_record h₆⟩ d

end Fits
end
end Theory.EventGeometry.Spherical
