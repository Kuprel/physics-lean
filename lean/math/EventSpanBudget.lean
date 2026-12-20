import math.EventSpanPair
import math.EventSpanTail

/-!
# A branch test and an error bound using four pairs

The missing angle, in turns, is controlled by the first gap.
Given any positive lower bound t on the relative angular rate
this gives a finite test for the inverse cosine and a one-sided
error bound decaying as the reciprocal of the image index.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
noncomputable section
open Real Set Orbital Optics

open Filter Topology

def cap (x t : ℝ) := ((1-x)^2-(t*x)^2)/(2*(t*x))
def branch (x t : ℝ) := 2*cap x t ≤ 1+t
def precision (x t : ℝ) := (cap x t)^2/(t*x)
def value (gate left right : Normal.PairRead) (j : ℕ) :=
  decode gate left right j / Normal.phase gate

variable {G : Exterior} {U : Factor G} {F : Flash G} {p : Pairs} {t : ℝ}

theorem identity (h : Recorded p U F 0) (j : ℕ) :
    drift p j = approximation p j * turn p j := by
  have q := h.phase_pos j
  have d : 1+upper p j = 1/portion p j := by
    have k := h.portion_pos j
    rw [upper]
    field_simp
    ring
  rw [approximation,deficitAt,d,drift,cumulative,turns,portion]
  field_simp

theorem spent (h : Recorded p U F 0) (x : 0 < t) (y : t ≤ spinRatio F) :
    missing U F ≤ cap (firstTurn p) t := by
  have u : 0 < firstTurn p := h.portion_pos 0
  have z := mul_le_mul_of_nonneg_right y u.le
  have d := nonneg U F
  rw [cap,le_div_iff₀ (by positivity)]
  linarith only [h.first_budget,pow_le_pow_left₀ (by positivity) z 2,
    mul_le_mul_of_nonneg_right z d]

theorem safe (h : Recorded p U F 0) (x : 0 < t) (y : t ≤ spinRatio F)
    (b : branch (firstTurn p) t) (j : ℕ) : drift p j < π := by
  obtain ⟨_,u,v⟩ := Tail.covered h j
  have r : 2*approximation p j < 1+spinRatio F := by
    unfold branch at b
    linarith only [u,v,y,b,spent h x y]
  rw [identity h]
  linarith only [mul_lt_mul_of_pos_right r (h.phase_pos j),h.below j]

theorem finite (h : Recorded p U F 0) (x : 0 < t) (y : t ≤ spinRatio F)
    (b : branch (firstTurn p) t) {j : ℕ} (n : 0 < j)
    {a c : Normal.PairRead} (u : Observed a U F j) (v : Observed c U F (j+1)) :
    0 < missing U F - value (p j) a c j ∧
      missing U F - value (p j) a c j ≤ precision (firstTurn p) t / j := by
  have k := h.phase_pos j
  rw [value,recovered h u v (safe h x y b j).le,identity h,turn,
    mul_div_cancel_right₀ _ (show Normal.phase (p j) ≠ 0 from k.ne')]
  obtain ⟨_,l,d⟩ := Tail.covered h j
  have z := sub_pos.mpr (l.trans_lt d)
  have w : 0 < firstTurn p := h.portion_pos 0
  have q := mul_le_mul y (Tail.order h j).1 (mul_nonneg (Nat.cast_nonneg _) w.le) (x.le.trans y)
  refine ⟨z,?_⟩
  rw [precision,div_div,le_div_iff₀ (by positivity)]
  linarith only [Tail.error h j,mul_le_mul_of_nonneg_right q z.le,
    pow_le_pow_left₀ (nonneg U F) (spent h x y) 2]

theorem converges (h : Recorded p U F 0) (x : 0 < t) (y : t ≤ spinRatio F)
    (b : branch (firstTurn p) t) {z : ℕ → Normal.PairRead} (w : ∀ j, Observed (z j) U F j) :
    Tendsto (fun j => value (p j) (z j) (z (j+1)) j) atTop (𝓝 (missing U F)) := by
  have k := (tendsto_const_nhds (x:=missing U F)).sub
    (tendsto_const_div_atTop_nhds_zero_nat (precision (firstTurn p) t))
  rw [sub_zero] at k
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' k tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with j n
    exact sub_le_comm.mp (finite h x y b n (w j) (w (j+1))).2
  · filter_upwards [eventually_gt_atTop 0] with j n
    exact (sub_pos.mp (finite h x y b n (w j) (w (j+1))).1).le

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
