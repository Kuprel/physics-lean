import math.EventShadow

/-!
# The optical barrier is not a local observable

In units with mass one, change the lapse only below radius five.
The entire smooth germ at radius six stays fixed. The maximum of
the optical potential can nevertheless increase without bound.
These alternative smooth profiles need not obey a vacuum equation.
-/

namespace Theory.EventGeometry.Orbital.Interior
noncomputable section
open Set Real Filter Topology
open scoped ContDiff

def lapse (c x : ℝ) := Orbit.lapse 1 x * (1 + c * smoothTransition (5-x))
def potential (f : ℝ → ℝ) (x : ℝ) := f x / x^2

theorem original : lapse 0 = Orbit.lapse 1 := by ext; simp [lapse]

theorem outside (c : ℝ) {x : ℝ} (h : 5 ≤ x) : lapse c x = Orbit.lapse 1 x := by
  simp [lapse,smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]

theorem local_lapse (c : ℝ) : lapse c =ᶠ[𝓝 6] Orbit.lapse 1 := by
  filter_upwards [lt_mem_nhds (show (5:ℝ)<6 from by norm_num)] with x h
  exact outside c h.le

theorem jets (c : ℝ) (n : ℕ) :
    iteratedDeriv n (lapse c) 6 = iteratedDeriv n (Orbit.lapse 1) 6 :=
  (local_lapse c).iteratedDeriv_eq n

theorem smooth (c : ℝ) : ContDiffOn ℝ ∞ (lapse c) (Ioi 2) := by
  intro x hx
  have h : x ≠ 0 := by simp at hx; linarith
  have e : ContDiffAt ℝ ∞ (lapse c) x := by
    unfold lapse Orbit.lapse
    exact (contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id h)).mul
      (contDiffAt_const.add (contDiffAt_const.mul
        (smoothTransition.contDiff.contDiffAt.comp x (contDiffAt_const.sub contDiffAt_id))))
  exact e.contDiffWithinAt

variable {c : ℝ} (hc : 0 ≤ c)
include hc

theorem positive {x : ℝ} (h : 2 < x) : 0 < lapse c x := by
  have a : 0 < Orbit.lapse 1 x := by
    rw [Orbit.lapse,sub_pos,div_lt_iff₀ (by linarith : 0 < x)]
    linarith
  have b := smoothTransition.nonneg (5-x)
  exact mul_pos a (by positivity)

omit hc in
theorem peak (c : ℝ) : potential (lapse c) 3 = (1+c)/27 := by
  rw [potential,lapse,smoothTransition.one_of_one_le (by norm_num),Orbit.lapse]
  ring

theorem bound {x : ℝ} (h : 2 ≤ x) : potential (lapse c) x ≤ (1+c)/27 := by
  have a : 0 < x := by linarith
  have b : 0 ≤ Orbit.lapse 1 x := by
    rw [Orbit.lapse,sub_nonneg,div_le_iff₀ a]
    linarith
  have e : 27*barrier 1 x ≤ 1 := by simpa using (maximum one_pos a).1
  have n : 0 ≤ barrier 1 x := div_nonneg b (sq_nonneg _)
  have s := mul_le_of_le_one_right hc (smoothTransition.le_one (5-x))
  calc
    potential (lapse c) x = barrier 1 x * (1+c*smoothTransition (5-x)) := by
      unfold potential barrier lapse
      ring
    _ ≤ barrier 1 x * (1+c) := mul_le_mul_of_nonneg_left (by linarith) n
    _ ≤ (1+c)/27 := by linarith [mul_le_mul_of_nonneg_right e (show 0 ≤ 1+c by positivity)]

/-- A common input rule assigning data to a local profile at the observer. -/
def Local {α : Type*} (read : (ℝ → ℝ) → α) :=
  ∀ f g : ℝ → ℝ, f =ᶠ[𝓝 6] g → read f = read g

omit hc in
theorem same_data {α : Type*} {read : (ℝ → ℝ) → α} (h : Local read) (c : ℝ) :
    read (lapse c) = read (Orbit.lapse 1) := h _ _ (local_lapse c)

end
end Theory.EventGeometry.Orbital.Interior
