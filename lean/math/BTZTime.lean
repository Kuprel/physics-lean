import math.BTZGenerator

/-!
# A time function on the entire regular exterior
-/
namespace Theory.BTZQuotient
open Matrix Theory.AdSGlobal Real Set
open scoped Matrix.Norms.Operator Topology
noncomputable section

open MeasureTheory

variable {L G M J p q r : ℝ}

/-- Ingoing to stationary time. The radial correction is single valued
under a turn, for either sign of the spin and at extremality. -/
def delay (L G M J p r : ℝ) :=
  ∫ z in p+1..r, 1/BTZ.lapse L G M J z

theorem Radii.delay_diff (h : Radii L G M J p q) (hL : 0 < L) (hG : 0 < G) (hr : p < r) :
    HasDerivAt (delay L G M J p) (1/BTZ.lapse L G M J r) r := by
  have c : ContinuousOn (fun z => 1/BTZ.lapse L G M J z) (Ioi p) := by
    intro z hz
    have hp := ((abs_nonneg q).trans h.order).trans_lt (mem_Ioi.mp hz)
    have hn := (h.lapse_pos hL hG (mem_Ioi.mp hz)).ne'
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_const.div _ hn
    unfold BTZ.lapse BTZ.lapseSq
    fun_prop (disch := positivity)
  exact intervalIntegral.integral_hasDerivAt_right
    (c.mono (ordConnected_Ioi.uIcc_subset (lt_add_one p) hr)).intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi c r hr)
    (c.continuousAt (isOpen_Ioi.mem_nhds hr))

/-- On the kernel of the time differential, the form is positive definite. -/
theorem spacelike (hr : 0 < r) (hf : 0 < BTZ.lapse L G M J r)
    {u w v : ℝ} (ht : u-(1/BTZ.lapse L G M J r)*w = 0)
    (hc : BTZ.normSq L G M J r ![u,w/r,v] ≤ 0) :
    u = 0 ∧ w = 0 ∧ v = 0 := by
  have he : u = w/BTZ.lapse L G M J r := by rw [sub_eq_zero] at ht; rw [ht]; ring
  let b := v - 4*G*J/r^2*(w/BTZ.lapse L G M J r)
  have s := BTZ.stationary_form L G M J r 0 w b hr.ne' hf.ne'
  rw [zero_add,← he,show b + 4*G*J/r^2*u = v by rw [he]; unfold b; ring,
    mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at s
  rw [s] at hc
  have n := div_nonneg (sq_nonneg w) hf.le
  have e : w^2/BTZ.lapse L G M J r = 0 :=
    le_antisymm (by linarith [mul_nonneg (sq_nonneg r) (sq_nonneg b)]) n
  have hw : w = 0 := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp e).resolve_right hf.ne')
  have eb : b = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (show r^2*b^2 = 0 from
    le_antisymm (by linarith) (by positivity))).resolve_left (by positivity))
  simp [hw] at he
  simp [b,hw] at eb
  exact ⟨he,hw,eb⟩

/-- Even a return to the same time and radius is impossible. An angular
speed suffices, so the argument permits arbitrary winding or angular charts. -/
theorem Radii.no_return (h : Radii L G M J p q) (hL : 0 < L) (hG : 0 < G)
    {a b : ℝ} (hab : a < b) {t y u w ω : ℝ → ℝ}
    (ht : ContinuousOn t (Icc a b)) (hy : ContinuousOn y (Icc a b))
    (hr : ∀ s ∈ Icc a b, p < y s)
    (dt : ∀ s ∈ Ioo a b, HasDerivAt t (u s) s)
    (dy : ∀ s ∈ Ioo a b, HasDerivAt y (w s) s)
    (hn : ∀ s ∈ Ioo a b, ¬(u s = 0 ∧ w s = 0 ∧ ω s = 0))
    (hc : ∀ s ∈ Ioo a b, BTZ.normSq L G M J (y s) ![u s,w s / y s,ω s] ≤ 0) :
    ¬ (t a = t b ∧ y a = y b) := by
  rintro ⟨et,ey⟩
  let T := fun s => t s - delay L G M J p (y s)
  have cc : ContinuousOn T (Icc a b) := by
    intro s hs
    exact (ht s hs).sub ((h.delay_diff hL hG (hr s hs)).continuousAt.comp_continuousWithinAt
      (hy s hs))
  have d (s) (hs : s ∈ Ioo a b) :
      HasDerivAt T (u s - (1/BTZ.lapse L G M J (y s))*w s) s :=
    (dt s hs).sub ((h.delay_diff hL hG (hr s (Ioo_subset_Icc_self hs))).comp s (dy s hs))
  obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_zero hab cc
    (by dsimp [T]; rw [et,ey]) d
  have hp := hr s (Ioo_subset_Icc_self hs)
  exact hn s hs (spacelike (((abs_nonneg _).trans h.order).trans_lt hp)
    (h.lapse_pos hL hG hp) e (hc s hs))

end
end Theory.BTZQuotient
