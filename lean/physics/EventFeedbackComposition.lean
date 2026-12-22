import math.EventFeedbackComposition
import physics.EventFeedbackReadout

/-!
# The matter fraction read from two events

Along the light clock, proper time is a cubic in the light time. Its
quadratic and cubic coefficients carry the expansion rate and the
deceleration, and both enter linearly. Two events give two linear
equations, so the four returns there determine both coefficients. Their
ratio is the fraction of the source that dilutes like matter.

In every coupled history this fraction equals the clocks' own share
`m p/(m p + ν q)` of the energy, whatever the coupling. A different
share would change the fourth return, so the readings test whether the
clocks themselves drive the expansion.

A return probability fixes a phase only up to its half cycle. When the
half cycle is known, as when a clock is followed through its turning
points, the inverse extends to every phase.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

/-! ## The example -/

theorem probe_share : probe.source.A/(probe.source.A+probe.source.B) = 18/25 := by
  rw [probe_source.1,probe_source.2]
  norm_num

/-- The four returns of the example, the last on the second half cycle of the
matter clock, give expansion rate `5/π`, cubic coefficient `18/π^2` and matter
fraction `18/25`. -/
theorem probe_fraction :
    growth (probe.event 0 0 (499/625) (577/625)) (probe.event 0 1 (247/625) (601/625)) = 5/π ∧
    braking (probe.event 0 0 (499/625) (577/625)) (probe.event 0 1 (247/625) (601/625)) =
      18/π^2 ∧
    fraction (probe.event 0 0 (499/625) (577/625)) (probe.event 0 1 (247/625) (601/625)) =
      18/25 := by
  have := pi_pos
  have m₃ : probe.m = 3/4 := rfl
  have late : probe.matterTimeOn 1 (601/625) = 20*π/9 := by
    rw [← probe_returns.2.2.2]
    refine probe.clocksOn (Set.mem_Icc.mpr ⟨?_,?_⟩)
    · rw [m₃]
      push_cast
      linarith
    · rw [m₃]
      push_cast
      linarith
  have e₁ : probe.event 0 0 (499/625) (577/625) = (π/3,2*π/3) := by
    rw [Pair.event,probe.lightTimeOn_zero,probe.matterTimeOn_zero,probe_times.1,probe_times.2.1]
  have e₂ : probe.event 0 1 (247/625) (601/625) = (2*π/3,20*π/9) := by
    rw [Pair.event,probe.lightTimeOn_zero,late,probe_times.2.2]
  have c := readout_cubic (u:=5/π) (w:=18/π^2) (x:=π/3) (y:=2*π/3) (by positivity)
    (by positivity) (ne_of_lt (by linarith))
  have q₁ : π/3+5/π*(π/3)^2/2+18/π^2*(π/3)^3/12 = 2*π/3 := by
    field_simp
    ring
  have q₂ : 2*π/3+5/π*(2*π/3)^2/2+18/π^2*(2*π/3)^3/12 = 20*π/9 := by
    field_simp
    ring
  rw [q₁,q₂] at c
  rw [e₁,e₂,fraction,c.1,c.2]
  refine ⟨rfl,rfl,?_⟩
  rw [div_eq_iff (by positivity),div_pow]
  ring

/-- In every admissible history, for every coupling, the returns `499/625` and
`577/625` at one event and `247/625` and `601/625` at another, the last on the
second half cycle of the matter clock, force matter fraction `18/25`, the
clocks' own share, and coupling `75/π^2`. -/
theorem probe_composition {κ : ℝ} {T : Lovelock.Natural} {C : History} {f g : ℝ → Spin}
    {s t : ℝ} (k : 0 < κ) (v : Calibrated T κ) (r : probe.Coupled T C f g)
    (us : s ∈ C.D) (ut : t ∈ C.D) (x₀ : 0 < C.η s) (d : C.η s < C.η t)
    (ms : C.τ s ≤ 4*π/3) (lt : C.η t ≤ π) (mt₀ : 4*π/3 ≤ C.τ t)
    (mt₁ : C.τ t ≤ 8*π/3)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) (O : probe.matter.transition (f t) = 601/625) :
    fraction (C.η s,C.τ s) (C.η t,C.τ t) = 18/25 ∧ κ = 75/π^2 := by
  have ν₁ : probe.ν = 1 := rfl
  have m₃ : probe.m = 3/4 := rfl
  have F := r.field k v
  have y : C.η s < C.τ s := by
    rw [F.1.elapsed us]
    exact (probe.world k).longer x₀
  have e₁ := r.toMotion.event (i:=0) (j:=0) us
    (by rw [ν₁,Set.mem_Icc]; push_cast; constructor <;> linarith)
    (by rw [m₃,Set.mem_Icc]; push_cast; constructor <;> linarith)
  have e₂ := r.toMotion.event (i:=0) (j:=1) ut
    (by rw [ν₁,Set.mem_Icc]; push_cast; constructor <;> linarith)
    (by rw [m₃,Set.mem_Icc]; push_cast; constructor <;> linarith)
  rw [L,M] at e₁
  rw [N,O] at e₂
  have c := r.composition k v us ut x₀.ne' (x₀.trans d).ne' d.ne
  rw [← e₁,← e₂] at c
  refine ⟨?_,?_⟩
  · rw [← e₁,← e₂]
    exact probe_fraction.2.2
  have b := c.2.1
  rw [probe_fraction.2.1,probe_source.1] at b
  rw [eq_div_iff (by positivity)]
  field_simp at b
  linarith

end
end Theory.EventGeometry.Feedback
