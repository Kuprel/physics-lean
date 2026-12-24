import math.EventPhaseSignal

/-!
# The rate cut is complete for strict lower bounds

Fix any early ray with positive winding. A sufficiently long finite
prefix rejects every prescribed candidate below the true spin ratio.
The necessity and eventual sufficiency use no matter or source bound beyond `Factor.small`.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Recorded
noncomputable section
open Real Set Filter Topology Orbital Optics

variable {G : Exterior} {U : Factor G} {F : Flash G} {p : Pairs} {k : ℕ} {t : ℝ}
  (h : Recorded p U F 0)
include h

theorem diverge : Tendsto (turns p) atTop atTop := by
  have a := h.phase_pos 0
  have l : Tendsto (fun n : ℕ => (n:ℝ)*(turn p 0/(2*π))) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  apply tendsto_atTop_mono _ l
  intro n
  have b : ∑ _i ∈ Finset.range n, turn p 0 ≤ ∑ i ∈ Finset.range n, turn p i := by
    apply Finset.sum_le_sum
    intro i _
    rw [(h.reads _).1,(h.reads _).1]
    exact mul_le_mul_of_nonneg_left (((U.counter F).gap_increases le_rfl).monotone
      (Nat.zero_le _)) F.omega_pos.le
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at b
  rw [turns,← mul_div_assoc]
  exact div_le_div_of_nonneg_right b (by positivity)

theorem rejected (a : 0 < k) (b : 0 < t) (u : t < spinRatio F) :
    ∀ᶠ n : ℕ in atTop, 0 < excess t (turns p k) (turns p n) k n := by
  have z : turns p 0 = 0 := by simp [turns]
  have m : 0 < turns p k := z ▸ h.adds a
  have w := h.diverge.const_mul_atTop
    (show 0 < 2*(t*turns p k)*(spinRatio F-t) from
      mul_pos (by positivity) (sub_pos.mpr u))
  filter_upwards [w.eventually (eventually_gt_atTop (((k:ℝ)-turns p k)^2))] with n l
  have d := h.strict.monotone (Nat.zero_le n)
  rw [h.partial_eq,h.partial_eq,z,Nat.cast_zero,mul_zero,sub_zero,mul_zero] at d
  have e := mul_nonneg (show 0 ≤ 2*(t*turns p k) by positivity)
    (nonneg_of_mul_nonneg_right d (by positivity : 0 < 2*π))
  rw [excess]
  linarith only [l,e,sq_nonneg (t*turns p k)]

theorem complete (a : 0 < k) (b : 1 ≤ t) :
    t < spinRatio F ↔ ∃ n ≥ k, rulesOut p k n t := by
  constructor
  · intro u
    exact ((eventually_ge_atTop k).and
      ((h.rejected a one_pos (faster F)).and (h.rejected a (one_pos.trans_le b) u))).exists
  · rintro ⟨_,l,m⟩
    exact h.excludes l m

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Recorded
