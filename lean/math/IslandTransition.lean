import Mathlib
import math.Irreducible

/-!
# A Page transition in the adiabatic JT bath model

Use the leading two-saddle approximation with negligible extremal entropy,
no greybody factors and all outgoing radiation collected from time zero.
The area entropy decays at rate k/2. The bath entropy current is twice
the area entropy loss. The island candidate has the remaining area cost.
These are inputs to this effective model. See arXiv:2104.00052, §4.1.
-/
namespace Theory.IslandTransition
open Real Filter Topology Set
noncomputable section

def island (S k t : ℝ) := S * exp (-(k/2 * t))
def bath (S k t : ℝ) := ∫ u in (0:ℝ)..t, k * island S k u
def radiation (S k t : ℝ) := min (bath S k t) (island S k t)
def page (k : ℝ) := 2 * log (3/2) / k

theorem integrated (S k t : ℝ) : bath S k t = 2 * (S - island S k t) := by
  have hd (u : ℝ) : HasDerivAt (fun s => -2 * island S k s) (k * island S k u) u := by
    unfold island
    convert! (((((hasDerivAt_id' u).const_mul (k/2)).neg).exp).const_mul S).const_mul (-2) using 1
    simp only [Pi.neg_apply]
    ring
  have hc : Continuous fun s => k * island S k s := by unfold island; fun_prop
  rw [bath,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (hc.intervalIntegrable _ _), show island S k 0 = S by simp [island]]
  ring

variable {S k : ℝ}

theorem cooling (hs : 0 < S) (hk : 0 < k) : StrictAnti (island S k) := by
  intro x y h
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
    (neg_lt_neg (mul_lt_mul_of_pos_left h (by positivity)))) hs

theorem crossing (S : ℝ) (hk : 0 < k) :
    0 < page k ∧ island S k (page k) = 2*S/3 ∧ bath S k (page k) = 2*S/3 := by
  have hp : 0 < log (3/2) := Real.log_pos (by norm_num)
  have hi : island S k (page k) = 2*S/3 := by
    rw [island,page,show k/2 * (2*log (3/2)/k) = log (3/2) by field_simp,
      Real.exp_neg, Real.exp_log (by norm_num)]
    ring
  rw [integrated, hi]
  exact ⟨by unfold page; positivity,rfl,by ring⟩

theorem switch (hs : 0 < S) (hk : 0 < k) (t : ℝ) :
    (bath S k t < island S k t ↔ t < page k) ∧
    (island S k t < bath S k t ↔ page k < t) := by
  have h := (crossing S hk).2.1
  rw [integrated, ← (cooling hs hk).lt_iff_gt (a := page k) (b := t),
    ← (cooling hs hk).lt_iff_gt (a := t) (b := page k), h]
  constructor <;> constructor <;> intro <;> linarith

theorem page_curve (hs : 0 < S) (hk : 0 < k) :
    StrictMonoOn (radiation S k) (Icc 0 (page k)) ∧
    StrictAntiOn (radiation S k) (Ici (page k)) ∧
    radiation S k (page k) = 2*S/3 ∧ Tendsto (radiation S k) atTop (𝓝 0) := by
  have h := crossing S hk
  have before (t) (ht : t ≤ page k) : radiation S k t = bath S k t :=
    min_eq_left (le_of_not_gt fun e => (not_lt_of_ge ht) ((switch hs hk t).2.mp e))
  have after (t) (ht : page k ≤ t) : radiation S k t = island S k t :=
    min_eq_right (le_of_not_gt fun e => (not_lt_of_ge ht) ((switch hs hk t).1.mp e))
  refine ⟨?_,?_, (after _ le_rfl).trans h.2.1,?_⟩
  · intro x hx y hy hxy
    rw [before _ hx.2, before _ hy.2, integrated, integrated]
    linarith [cooling hs hk hxy]
  · intro x hx y hy hxy
    rw [after _ hx, after _ hy]
    exact cooling hs hk hxy
  · have ht := (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (show 0 < k/2 by positivity))).const_mul S
    rw [mul_zero] at ht
    exact ht.congr' ((eventually_ge_atTop (page k)).mono fun t h => (after t h).symm)
end
end Theory.IslandTransition
