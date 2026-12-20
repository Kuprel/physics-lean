import math.EventMeasuredClock

/-!
# Positive precision at each usable table

Given any positive requested relative precision in both decoded
coefficients, some strictly positive log-error budget certifies
it around every usable spherical table. This is a pointwise
statement. No common margin at launch is assumed.
-/
namespace Theory.EventGeometry.Spherical
noncomputable section
open Real Orbital JacobiEvolution.Coupled Filter Topology
open scoped Matrix.Norms.Operator

structure Reading (w : Window) where
  trial : Trial
  ε : ℝ
  check : trial.Certifies w ε

namespace Reading
variable {w : Window} (c : Reading w) {p : Snapshot} {S : Site} {t : ℝ}

def Matches (p : Snapshot) :=
  Full.RowError c.ε c.trial.data p ∨
    ∃ b > 0, Full.Tolerance b (b*c.ε) c.trial.data p

theorem valid (e : c.Matches p) (d : Seen p S t) : Full.Good p ∧ w.Covers p := by
  rcases e with h|⟨b,l,h⟩
  · exact c.trial.from_logs c.check h d
  have k := mul_nonneg l.le c.check.1
  exact c.trial.from_absolute l k (by rw [mul_div_cancel_left₀ _ l.ne']; exact c.check) h d

theorem own : c.Matches c.trial.data :=
  Or.inl (Full.LogError.row (fun _ _ => by simpa using c.check.1))

end Reading

namespace Trial
variable (T : Trial)

theorem cost_nonneg {ε : ℝ} (k : T.Safe (logRadius ε)) (v : 0 ≤ ε) :
    0 ≤ T.cost (logRadius ε) := by
  have g := sub_pos.mpr k.1
  have f := sub_pos.mpr k.2
  have e : 0 ≤ logRadius ε := by unfold logRadius; positivity
  unfold cost Full.tideBudget Full.spinBudget
  positivity

theorem positive_window {δ : ℝ} (w : 0 < δ) (u : 0 < T.s) (v : 0 < T.r)
    (a : Full.spinResidual T.data T.W = 0)
    (b : Full.tideResidual T.data T.W T.U.force = 0) :
    ∃ ε > 0, T.Certifies (Window.around δ T.U.mid T.U.q) ε := by
  have z : logRadius 0 = 0 := by simp [logRadius]
  have j : T.cost (logRadius 0) = 0 := by simp [z,cost,Full.tideBudget,Full.spinBudget,a,b]
  have c : ContinuousAt (fun ε => T.cost (logRadius ε)) 0 := by
    have g : T.s - 2*logRadius 0 ≠ 0 := by rw [z]; simpa using u.ne'
    have f : T.r - logRadius 0 ≠ 0 := by rw [z]; simpa using v.ne'
    unfold cost Full.tideBudget Full.spinBudget
    unfold logRadius at g f ⊢
    fun_prop (disch := assumption)
  have r : ContinuousAt logRadius 0 := by unfold logRadius; fun_prop
  have m : ∀ᶠ ε in 𝓝 (0:ℝ), T.Safe (logRadius ε) ∧
      2*T.cost (logRadius ε) < δ*T.U.mid := by
    have s := (r.const_mul 2).eventually (gt_mem_nhds (show 2*logRadius 0 < T.s by simpa [z] using u))
    have t := r.eventually (gt_mem_nhds (show logRadius 0 < T.r by rwa [z]))
    have y := (c.const_mul 2).eventually (gt_mem_nhds
      (show 2*T.cost (logRadius 0) < δ*T.U.mid by rw [j,mul_zero]; exact mul_pos w T.U.positive))
    exact (s.and t).and y
  obtain ⟨ε,h,k,l⟩ := (eventually_mem_nhdsWithin.and
    (m.filter_mono (show 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds))).exists
  have p : 0 < ε := h
  exact ⟨ε,p,p.le,k,T.encloses_relative (T.cost_nonneg k p.le) l.le⟩

end Trial

theorem Seen.positive_precision {p : Snapshot} {S : Site} {t δ : ℝ}
    (d : Seen p S t) (g : Full.Good p) (w : 0 < δ) :
    ∃ c : Reading (Window.around δ (slope p) (intercept p)),
    0 < c.ε ∧ c.trial.data = p ∧ c.Matches p := by
  obtain ⟨a,b,U,m,h,y⟩ := d.equations g
  obtain ⟨s,z,f⟩ := Full.Rigid.margin g.2
  obtain ⟨v,k⟩ := Full.gain_inv g.1
  let T : Trial := ⟨p,U,Solver.omega p,a.1,s,_,f,k⟩
  have x : Full.spinResidual T.data T.W = 0 := sub_eq_zero.mpr a.2.symm
  have q : Full.tideResidual T.data T.W T.U.force = 0 := by
    rw [m] at b
    exact sub_eq_zero.mpr b
  obtain ⟨ε,l,r⟩ := T.positive_window w z v x q
  rw [h,y]
  let c : Reading (Window.around δ U.mid U.q) := ⟨T,ε,r⟩
  exact ⟨c,l,rfl,c.own⟩

end
end Theory.EventGeometry.Spherical
