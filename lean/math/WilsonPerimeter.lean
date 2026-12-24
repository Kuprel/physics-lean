import math.WilsonTwoScales
import math.WilsonWeakTension

/-!
# The string tension at weak coupling is at most of the order of the square of the coupling

Let P be any infinite-volume limit of the Wilson theory on ℤ^d with a compact gauge group and a
unitary representation of dimension N, with weight exp(-β ∑ (1 - Re tr ρ(plaquette)/N)). Put
l = N²/β. The dimension is d = `Extra.D` + 3.

In every dimension d ≥ 3:

* A loop with sides T ≤ r has mean at least 1 - 11520000 (1 + ⌈log₂ T⌉) l r (`Limit.loop_log`).
* For l ≤ 1/4 the string tension is at most 10¹⁶ l² log(1/l)² (`Limit.tension_log`).

In every dimension d ≥ 4:

* A loop with sides T ≤ r has mean at least 1 - 7840000 l r (`Limit.loop_le`). The bound contains the
  perimeter only and no logarithm of the sides.
* For l ≤ 1/4 the string tension is at most 10¹⁴ l² (`Limit.tension_sq`).

The constants do not depend on the dimension, the group, N or the limit. This removes the factor
exp(22 √(log(1/l))) of `math.WilsonWeakTension`.
-/

set_option autoImplicit false

namespace Theory.WilsonPerimeter
open MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCharge Theory.WilsonTension
noncomputable section

/-- For m ≥ 1/c the number -log m is at most c (1 - m). -/
theorem log_le {c m : ℝ} (hm : 0 < m) (h1 : m ≤ 1) (h : 1 ≤ c * m) :
    -Real.log m ≤ c * (1 - m) := by
  have q := Real.one_sub_inv_le_log_of_pos hm
  have i : c * (1 - m) - (m⁻¹ - 1) = (1 - m) * (c * m - 1) / m := by field_simp
  have p : 0 ≤ (1 - m) * (c * m - 1) / m :=
    div_nonneg (mul_nonneg (by linarith only [h1]) (by linarith only [h])) hm.le
  linarith only [q,i,p]

theorem log_two_twice : 1 ≤ Real.log 4 := by
  rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
  have := Real.log_two_gt_d9
  push_cast
  linarith only [this]

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- The first plaquette bounds the string tension when the coupling is not small. -/
theorem first (h : Limit R ν β P) (hb : 0 < β) (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) :
    tension R P ≤ 11 * ((Fintype.card N : ℝ)^2/β) := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have l0 : 0 < (Fintype.card N : ℝ)^2/β := by positivity
  refine (tension_rate h hb.le le_rfl le_rfl).trans ?_
  have a := lack_one h hb 1 (by simpa using small)
  have e := Real.exp_one_lt_d9
  have p := h.mean_pos hb small 1 1
  have m := mul_le_mul_of_nonneg_right e.le l0.le
  rw [lack,Nat.cast_one,mul_one] at a
  have c := log_le (c := 4) p (mean_le h 1 1) (by linarith only [a,m,small])
  rw [rate,Nat.cast_one,mul_one,div_one]
  linarith only [c,a,m,l0]

/-- **The loss of a loop is at most a constant times the coupling, the longer side and the logarithm
of the shorter side**, in every dimension d ≥ 3. -/
theorem _root_.Theory.WilsonVacuum.Limit.loop_log (h : Limit R ν β P) (hb : 0 < β) {r T : ℕ}
    (hr : 1 ≤ r) (hT : T ≤ r) :
    1 - mean R P r T ≤ 11520000 * (1 + Nat.clog 2 T) * ((Fintype.card N : ℝ)^2/β * r) := by
  have l0 : 0 ≤ (Fintype.card N : ℝ)^2/β * r := by positivity
  rcases le_total (8 * ((Fintype.card N : ℝ)^2/β) * r) 1 with s | s
  · exact WilsonScaleLog.loss (h.planar hb) hr hT s
  have c : 0 ≤ (Nat.clog 2 T : ℝ) * ((Fintype.card N : ℝ)^2/β * r) :=
    mul_nonneg (Nat.cast_nonneg _) l0
  linarith only [(mean_form h hb.le r).nonneg T,s,l0,c]

/-- **The string tension is at most a constant times the square of the coupling and of its
logarithm**, in every dimension d ≥ 3. -/
theorem _root_.Theory.WilsonVacuum.Limit.tension_log (h : Limit R ν β P) (hb : 0 < β)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) :
    tension R P ≤ 10^16 * ((Fintype.card N : ℝ)^2/β)^2 *
      Real.log (1/((Fintype.card N : ℝ)^2/β))^2 := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have l0 : 0 < (Fintype.card N : ℝ)^2/β := by positivity
  rcases le_or_gt (11520000 * ((Fintype.card N : ℝ)^2/β)) 1 with s | s
  · obtain ⟨J,a,b⟩ := WilsonScaleLog.area (h.planar hb) l0 s
    have w : 1 ≤ 2^J := Nat.one_le_pow _ _ (by norm_num)
    refine (tension_rate h hb.le w w).trans ?_
    have w0 : (0:ℝ) < ((2^J : ℕ) : ℝ) := by exact_mod_cast w
    rw [rate,div_le_iff₀ (mul_pos w0 w0)]
    rw [lack] at a b
    have c := log_le (c := 2) (m := mean R P (2^J) (2^J)) (by linarith only [a])
      (mean_le h _ _) (by linarith only [a])
    exact c.trans b
  have q : 1 ≤ Real.log (1/((Fintype.card N : ℝ)^2/β)) := by
    have t := log_two_twice
    refine t.trans (Real.log_le_log (by norm_num) ?_)
    rw [le_div_iff₀ l0]
    exact small
  have q2 := one_le_pow₀ (n := 2) q
  have t := mul_le_mul_of_nonneg_right s.le l0.le
  have z := mul_le_mul_of_nonneg_left q2 (sq_nonneg ((Fintype.card N : ℝ)^2/β))
  linarith only [first h hb small,t,z,l0]

end

section
variable [Deep]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- **The loss of a loop is at most a constant times the coupling and the longer side**, in every
dimension d ≥ 4. -/
theorem _root_.Theory.WilsonVacuum.Limit.loop_le (h : Limit R ν β P) (hb : 0 < β) {r T : ℕ}
    (hr : 1 ≤ r) (hT : T ≤ r) :
    1 - mean R P r T ≤ 7840000 * ((Fintype.card N : ℝ)^2/β * r) := by
  have l0 : 0 ≤ (Fintype.card N : ℝ)^2/β * r := by positivity
  rcases le_total (16 * ((Fintype.card N : ℝ)^2/β) * r) 1 with s | s
  · exact WilsonScaleSum.loss (h.spread hb) hr hT s
  linarith only [(mean_form h hb.le r).nonneg T,s,l0]

/-- **The string tension is at most a constant times the square of the coupling**, in every dimension
d ≥ 4. -/
theorem _root_.Theory.WilsonVacuum.Limit.tension_sq (h : Limit R ν β P) (hb : 0 < β)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) :
    tension R P ≤ 10^14 * ((Fintype.card N : ℝ)^2/β)^2 := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have l0 : 0 < (Fintype.card N : ℝ)^2/β := by positivity
  rcases le_or_gt (3920000 * ((Fintype.card N : ℝ)^2/β)) 1 with s | s
  · obtain ⟨K,a,b⟩ := WilsonScaleSum.area (h.spread hb) l0 s
    have w : 1 ≤ 4^K := Nat.one_le_pow _ _ (by norm_num)
    refine (tension_rate h hb.le w w).trans ?_
    have w0 : (0:ℝ) < ((4^K : ℕ) : ℝ) := by exact_mod_cast w
    rw [rate,div_le_iff₀ (mul_pos w0 w0)]
    rw [lack] at a b
    have c := log_le (c := 2) (m := mean R P (4^K) (4^K)) (by linarith only [a])
      (mean_le h _ _) (by linarith only [a])
    exact c.trans b
  have t := mul_le_mul_of_nonneg_right s.le l0.le
  linarith only [first h hb small,t,l0]

end

end
end Theory.WilsonPerimeter
