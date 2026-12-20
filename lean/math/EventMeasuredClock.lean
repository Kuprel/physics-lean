import math.EventClockMargins
import math.EventSphericalEstimate
import math.EventSurveyPrecision

/-!
# From a possibly noisy probability table to a certified tangent line

The analyst supplies an approximate rotation and a proposed symmetric
force in any orthogonal frame. The measured central table need not
solve either equation. A finite residual test controls every underlying
circular record compatible with the probability error.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Matrix Orbital JacobiEvolution.Coupled
open scoped Matrix.Norms.Operator

def Site.axes (S : Site) (Q : Mat) (o : Q*Qᵀ = 1) : Axes :=
  ⟨S.radial,S.a,S.vertical,S.ordering.1.le,S.ordering.2.le,S.ha,Q,o⟩

theorem Site.axes_q (S : Site) {Q : Mat} (o : Q*Qᵀ = 1) : (S.axes Q o).q = S.q := by
  change S.a / (S.a / S.q) = S.q
  rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ S.ha.ne']

theorem Seen.equations {p : Snapshot} {S : Site} {t : ℝ}
    (d : Seen p S t) (g : Full.Good p) :
    Full.Solves p (Solver.omega p) ∧
    p.1.B * Solver.force p = p.1.A*Solver.omega p-Solver.omega p*p.1.A-p.2.A ∧
    ∃ U : Axes, Solver.force p = U.force ∧ slope p = U.mid ∧ intercept p = U.q := by
  have k := d.line g
  obtain ⟨Q,o,e⟩ := d
  obtain ⟨a,b⟩ := Seen.recovered g o e
  refine ⟨?_,Matrix.mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp g.1),
    S.axes Q o,b,k.1,k.2.2.trans (S.axes_q o).symm⟩
  rw [a,e]
  exact Full.solution (S.rotating Q o) (S.rotation_skew Q)

structure Trial where
  data : Snapshot
  U : Axes
  W : Mat
  skew : Wᵀ = -W
  s : ℝ
  r : ℝ
  gap : Full.Gap data.1.B s
  gain : Full.Gain data.1.B r

namespace Trial
variable (T : Trial) {p : Snapshot} {S : Site} {t e ε : ℝ} {w : Window}

def cost (e : ℝ) := Full.tideBudget T.data T.W T.U.force T.s T.r e

def Safe (e : ℝ) := 2*e < T.s ∧ e < T.r

theorem usable (k : T.Safe e) (c : Full.Close T.data p e) : Full.Good p :=
  Solver.stable_test c T.gap T.gain k.1 k.2

theorem error (k : T.Safe e) (c : Full.Close T.data p e) (d : Seen p S t) :
    |slope p - T.U.mid| ≤ T.cost e ∧ |intercept p - T.U.q| ≤ 2*T.cost e / T.U.high := by
  obtain ⟨a,b,U,h,h₁,h₂⟩ := d.equations (T.usable k c)
  have r := c.tide_bound (K := T.U.force) T.skew a b T.gap T.gain k.1 k.2
  rw [h] at r
  obtain ⟨u,v⟩ := T.U.errors U
  rw [h₁,h₂,abs_sub_comm U.mid,abs_sub_comm U.q,le_div_iff₀ T.U.high_pos]
  exact ⟨u.trans r,v.trans (mul_le_mul_of_nonneg_left r (by norm_num))⟩

def Encloses (w : Window) (e : ℝ) :=
  w.a.lo ≤ T.U.mid - T.cost e ∧ T.U.mid + T.cost e ≤ w.a.hi ∧
  w.q.lo ≤ T.U.q - 2*T.cost e/T.U.high ∧ T.U.q + 2*T.cost e/T.U.high ≤ w.q.hi

theorem encloses_relative {δ : ℝ} (b : 0 ≤ T.cost e)
    (h : 2*T.cost e ≤ δ*T.U.mid) :
    T.Encloses (Window.around δ T.U.mid T.U.q) e := by
  have y : 2*T.cost e/T.U.high ≤ δ*T.U.q := by
    rw [Axes.q,← mul_div_assoc]
    exact div_le_div_of_nonneg_right h T.U.high_pos.le
  simp only [Encloses,Window.around,Band.relative]
  constructor
  · linarith only [b,h]
  refine ⟨by linarith only [b,h],?_,?_⟩ <;> linarith only [y]

theorem covers (k : T.Safe e) (h : T.Encloses w e)
    (c : Full.Close T.data p e) (d : Seen p S t) : w.Covers p := by
  obtain ⟨a,b⟩ := T.error k c d
  obtain ⟨j,l,m,n⟩ := h
  rw [Window.Covers,Band.Holds,Band.Holds]
  exact ⟨⟨by linarith only [j,abs_le.mp a],by linarith only [l,abs_le.mp a]⟩,
    ⟨by linarith only [m,abs_le.mp b],by linarith only [n,abs_le.mp b]⟩⟩

def logRadius (ε : ℝ) := 3*(ε/π)

def Certifies (w : Window) (ε : ℝ) :=
  0 ≤ ε ∧ T.Safe (logRadius ε) ∧ T.Encloses w (logRadius ε)

theorem from_logs (h : T.Certifies w ε) (c : Full.RowError ε T.data p) (d : Seen p S t) :
    Full.Good p ∧ w.Covers p := by
  have x : Full.Close T.data p (logRadius ε) := by simpa [logRadius] using c.blocks h.1
  exact ⟨T.usable h.2.1 x,T.covers h.2.1 h.2.2 x d⟩

theorem from_absolute {b : ℝ} (l : 0 < b) (u : 0 ≤ ε)
    (h : T.Certifies w (ε/b)) (c : Full.Tolerance b ε T.data p) (d : Seen p S t) :
    Full.Good p ∧ w.Covers p := by
  have x : Full.Close T.data p (logRadius (ε/b)) := by
    simpa [logRadius,div_div_eq_mul_div,div_div] using c.close l u
  exact ⟨T.usable h.2.1 x,T.covers h.2.1 h.2.2 x d⟩

end Trial
end
end Theory.EventGeometry.Spherical
