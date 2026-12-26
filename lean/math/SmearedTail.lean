import Mathlib
import math.Irreducible

/-!
# Positive time smearing preserves exponential upper rates

Start with a decreasing function on positive times with a finite
plateau. Average its forward translates using any probability law.
No compact support or moments of the delay are needed. The rate
bound can be read from the average even if an unknown disconnected
constant was subtracted before the measurement.
-/
namespace Theory.SmearedTail
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set Topology

variable {A : ℝ → ℝ} {p a C δ t R : ℝ}

structure Decreases (A : ℝ → ℝ) (p : ℝ) : Prop where
  anti : AntitoneOn A (Ioi 0)
  tends : Tendsto A atTop (𝓝 p)

theorem Decreases.lower (h : Decreases A p) (u : 0 < t) : p ≤ A t :=
  le_of_tendsto h.tends ((eventually_ge_atTop t).mono fun _ r => h.anti u (u.trans_le r) r)

def future (A : ℝ → ℝ) (t s : ℝ) := A (t + max s 0)

theorem Decreases.sandwich (h : Decreases A p) (u : 0 < t) (s : ℝ) :
    p ≤ future A t s ∧ future A t s ≤ A t := by
  have e : t ≤ t+max s 0 := le_add_of_nonneg_right (le_max_right _ _)
  exact ⟨h.lower (u.trans_le e),h.anti u (u.trans_le e) e⟩

theorem Decreases.monotone_delay (h : Decreases A p) (u : 0 < t) :
    Antitone (future A t) :=
  fun _ _ v => h.anti (by rw [mem_Ioi]; positivity)
    (by rw [mem_Ioi]; positivity) (add_le_add_right (max_le_max v le_rfl) _)

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

def average (ν : Measure ℝ) (A : ℝ → ℝ) (t : ℝ) := ∫ s, future A t s ∂ν

theorem integrable (h : Decreases A p) (u : 0 < t) : Integrable (future A t) ν := by
  apply (integrable_const (|p|+|A t|)).mono' (h.monotone_delay u).measurable.aestronglyMeasurable
  filter_upwards with s
  rw [Real.norm_eq_abs,abs_le]
  have b := h.sandwich u s
  constructor
  · linarith [neg_le_abs p,abs_nonneg (A t)]
  linarith [le_abs_self (A t),abs_nonneg p]

theorem plateau (h : Decreases A p) : Tendsto (average ν A) atTop (𝓝 p) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.tends ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t u
    simpa [average] using integral_mono (integrable_const p) (integrable ν h u)
      (fun s => (h.sandwich u s).1)
  filter_upwards [eventually_gt_atTop 0] with t u
  simpa [average] using integral_mono (integrable ν h u) (integrable_const (A t))
    (fun s => (h.sandwich u s).2)

theorem mass : ∃ R : ℝ, 0 ≤ R ∧ 0 < ν.real (Iic R) := by
  by_contra! e
  have small (n : ℕ) : ν (Iic (n:ℝ)) = 0 := by
    by_contra d
    exact (e n (Nat.cast_nonneg n)).not_gt (ENNReal.toReal_pos d (by finiteness))
  have z : ν (⋃ n : ℕ, Iic (n:ℝ)) = 0 := measure_iUnion_null small
  have a : univ ⊆ ⋃ n : ℕ, Iic (n:ℝ) := fun x _ =>
    mem_iUnion.mpr (exists_nat_ge x)
  have := measure_mono_null a z
  simp at this

theorem below (h : Decreases A p) (u : 0 < t) (r : 0 ≤ R) :
    ν.real (Iic R) * (A (t+R)-p) ≤ average ν A t-p := by
  let v := A (t+R)-p
  have b : (Iic R).indicator (fun _ => v) ≤ fun s => future A t s - p := by
    intro s
    by_cases e : s ∈ Iic R
    · rw [indicator_of_mem e]
      exact sub_le_sub_right (h.anti
        (show 0 < t+max s 0 by positivity) (show 0 < t+R by positivity)
        (add_le_add_right (max_le e r) t)) p
    rw [indicator_of_notMem e]
    exact sub_nonneg.mpr (h.sandwich u s).1
  have k := integral_mono ((integrable_const v).indicator measurableSet_Iic)
    ((integrable ν h u).sub (integrable_const p)) b
  simp only [Pi.sub_apply] at k
  rw [integral_indicator_const _ measurableSet_Iic,smul_eq_mul,integral_sub
    (integrable ν h u) (integrable_const p),integral_const,probReal_univ,one_smul] at k
  exact k

theorem recover (h : Decreases A p) (d : 0 < δ)
    (b : ∀ᶠ t in atTop, |average ν A t - a| ≤ C * Real.exp (-δ*t)) :
    a = p ∧ ∃ K, ∀ᶠ t in atTop, A t - p ≤ K * Real.exp (-δ*t) := by
  have z := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos d))
  have u := le_of_tendsto_of_tendsto ((plateau ν h).sub_const a).abs (z.const_mul C) b
  rw [mul_zero] at u
  have e := sub_eq_zero.mp (abs_nonpos_iff.mp u)
  subst a
  obtain ⟨R,r,q⟩ := mass ν
  refine ⟨rfl,C * Real.exp (δ*R) / ν.real (Iic R),?_⟩
  have l : Tendsto (fun t => t-R) atTop atTop := by
    simpa only [sub_eq_add_neg,id] using tendsto_atTop_add_const_right atTop (-R) tendsto_id
  filter_upwards [l.eventually b,l.eventually (eventually_gt_atTop 0)] with t wt ut
  have k := (below ν h ut r).trans ((le_abs_self _).trans wt)
  rw [sub_add_cancel] at k
  rw [div_mul_eq_mul_div,le_div_iff₀ q,mul_comm,mul_assoc,← Real.exp_add,
    show δ*R + -δ*t = -δ*(t-R) by ring]
  exact k

end
end Theory.SmearedTail
