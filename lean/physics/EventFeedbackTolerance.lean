import math.EventFeedbackTolerance
import physics.EventFeedbackReadout

/-!
# The feedback forecast at finite precision

A measured return probability is a frequency, so every input carries an
error. The forecasts of the readout module depend continuously on their
inputs whenever the first light time is positive. Inputs close enough to
three readings therefore place the held-out return close to their
forecast. One tolerance serves every coupled history and every coupling.

In the example with an unknown coupling, inputs within `1/1000` of their
nominal values place the fourth return within `7/625` of `601/625`. The
fixed-background forecast from the same light return is at most
`578/625`, so the two forecasts stay apart.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set Filter Topology

/-- In every admissible history and for every coupling, returns within `1/1000`
of `499/625` and `577/625` at one event and of `247/625` at another place the
matter return at the second event within `7/625` of `601/625`. They confine the
coupling to `[71/π^2, 79/π^2]` and the scale there to `[6.1, 6.6]`. Holding
the scale at one would forecast at most `578/625` from the same light return. -/
theorem probe_tolerates {κ : ℝ} {T : Lovelock.Natural} {C : History} {f g : ℝ → Spin}
    {s t : ℝ} (k : 0 < κ) (v : Calibrated T κ) (r : probe.Coupled T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π)
    (L : |probe.light.transition (g s) - 499/625| ≤ 1/1000)
    (M : |probe.matter.transition (f s) - 577/625| ≤ 1/1000)
    (N : |probe.light.transition (g t) - 247/625| ≤ 1/1000) :
    |probe.matter.transition (f t) - 601/625| ≤ 7/625 ∧
    71/π^2 ≤ κ ∧ κ ≤ 79/π^2 ∧ 61/10 ≤ C.a t ∧ C.a t ≤ 33/5 ∧
    fringe probe.matter.chance (probe.m*probe.lightTime (probe.light.transition (g t))) ≤
      578/625 := by
  have π₀ := pi_pos
  have F := r.field k v
  have ν₁ : probe.ν = 1 := rfl
  have m₃ : probe.m = 3/4 := rfl
  have e₅ : probe.lightTime (probe.light.transition (g t)) = C.η t :=
    (r.readout k v u (by rw [ν₁,one_mul]; exact b₀) (by rw [ν₁,one_mul]; exact b₁)).1
  rw [e₅,(r.toMotion.probabilities u).1,probe_values.1,m₃]
  rw [(r.toMotion.probabilities us).2,probe_values.2.1,ν₁,one_mul] at L
  rw [(r.toMotion.probabilities us).1,probe_values.1,m₃] at M
  rw [(r.toMotion.probabilities u).2,probe_values.2.1,ν₁,one_mul] at N
  have y₀ : C.η s < C.τ s := by
    rw [F.1.elapsed us]
    exact (probe.world k).longer l₀
  obtain ⟨xs,zs,xt⟩ := probe_phases l₀.le l₁ (by linarith) (by linarith) b₀ b₁ L M N
  have h₀ := (probe.world k).h_pos
  have es : C.τ s/π = C.η s/π + ((probe.world k).h*π)*(C.η s/π)^2/2 +
      3*((probe.world k).h*π)^2*(C.η s/π)^3/50 := by
    rw [F.1.elapsed us,probe.world_time k,Fluid.time,probe_source.1,probe_source.2]
    field_simp
    ring
  have et : C.τ t/π = C.η t/π + ((probe.world k).h*π)*(C.η t/π)^2/2 +
      3*((probe.world k).h*π)^2*(C.η t/π)^3/50 := by
    rw [F.1.elapsed u,probe.world_time k,Fluid.time,probe_source.1,probe_source.2]
    field_simp
    ring
  have hb := rate_window (by positivity)
    (by rw [le_div_iff₀ π₀]; linarith) (by rw [div_le_iff₀ π₀]; linarith)
    (by rw [le_div_iff₀ π₀]; linarith) (by rw [div_le_iff₀ π₀]; linarith) es
  have z₀ : 1997/3000 ≤ C.η t/π := by
    rw [le_div_iff₀ π₀]
    linarith
  have z₁ : C.η t/π ≤ 2003/3000 := by
    rw [div_le_iff₀ π₀]
    linarith
  have ft := phase_forecast hb.1 hb.2 z₀ z₁ et
  have c := (probe.world k).coupling
  change 3*(probe.world k).h^2/(probe.source.A+probe.source.B) = κ at c
  rw [probe_source.1,probe_source.2] at c
  have κh : κ*π^2 = 3*((probe.world k).h*π)^2 := by linear_combination (-π^2)*c
  have cw := coupling_window hb.1 hb.2
  have sc : C.a t = 1 + ((probe.world k).h*π)*(C.η t/π) +
      9/50*((probe.world k).h*π)^2*(C.η t/π)^2 := by
    rw [F.1.scale u,probe.world_scale k,Fluid.scale,probe_source.1,probe_source.2]
    field_simp
    ring
  have sw := scale_window hb.1 hb.2 z₀ z₁
  refine ⟨probe_late ?_,?_,?_,?_,?_,probe_flat ?_⟩
  · have q := mul_div_cancel₀ (C.τ t) π₀.ne'
    rw [show 3/4*C.τ t - 5*π/3 = π*(3/4*(C.τ t/π) - 5/3) by linear_combination (-3/4:ℝ)*q,
      abs_mul,abs_of_pos π₀]
    exact mul_le_mul_of_nonneg_left ft π₀.le
  · rw [div_le_iff₀ (by positivity),κh]
    exact cw.1
  · rw [le_div_iff₀ (by positivity),κh]
    exact cw.2
  · rw [sc]
    exact sw.1
  · rw [sc]
    exact sw.2
  rw [abs_le]
  constructor <;> linarith [xt.1,xt.2]

end
end Theory.EventGeometry.Feedback
