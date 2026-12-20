import math.EventRadialWeights

/-!
# The same arrival theorem for the independent radial function

Extrema of the weight are needed only on the compact interval
from emission to reception. No radial asymptotics are imposed.
-/
namespace Theory.EventGeometry.Spherical.Radial.Factor
noncomputable section
open Real Set Optics intervalIntegral

variable {G : Exterior} (U : Factor G) (F : Flash G) {u : ℝ}

structure Bounds where
  lo : ℝ
  hi : ℝ
  low : 0 < lo
  high : 0 < hi
  holds : ∀ r ∈ Icc F.s F.o, lo ≤ U.weight r ∧ U.weight r ≤ hi

theorem bounded : Nonempty (U.Bounds F) := by
  have p := U.weight_cont.mono (below_arc (o:=F.o) F.inner)
  have w := nonempty_Icc.mpr F.span.le
  obtain ⟨x,h,a⟩ := isCompact_Icc.exists_isMinOn w p
  obtain ⟨y,k,b⟩ := isCompact_Icc.exists_isMaxOn w p
  exact ⟨U.weight x,U.weight y,U.weight_pos (F.inner.trans_le h.1),
    U.weight_pos (F.inner.trans_le k.1),fun _ q => ⟨a q,b q⟩⟩

def bounds := Classical.choice (U.bounded F)

theorem squeeze (v : Valid G u) :
    (U.bounds F).lo*angle G F.s F.o u ≤ U.bend F u ∧
    U.bend F u ≤ (U.bounds F).hi*angle G F.s F.o u := by
  have a := v.clear.turn.mono (below_arc (o:=F.o) F.inner)
  have b := (U.turn_cont v.clear).mono (below_arc (o:=F.o) F.inner)
  have c (r : ℝ) (p : r ∈ Icc F.s F.o) : 0 ≤ turnRate G u r :=
    div_nonneg (div_nonneg v.1 (sq_nonneg _)) (v.clear.positive (F.inner.trans_le p.1)).le
  unfold angle bend
  rw [← integral_const_mul,← integral_const_mul]
  constructor
  · apply integral_mono_on F.span.le _ (b.intervalIntegrable_of_Icc F.span.le)
      (fun r p => mul_le_mul_of_nonneg_right ((U.bounds F).holds r p).1 (c r p))
    exact (continuousOn_const.mul a).intervalIntegrable_of_Icc F.span.le
  · apply integral_mono_on F.span.le (b.intervalIntegrable_of_Icc F.span.le) _
      (fun r p => mul_le_mul_of_nonneg_right ((U.bounds F).holds r p).2 (c r p))
    exact (continuousOn_const.mul a).intervalIntegrable_of_Icc F.span.le

theorem unbounded (M : ℝ) : ∃ u, Valid G u ∧ M < U.bend F u := by
  obtain ⟨u,v,h⟩ := F.unbounded (M/(U.bounds F).lo)
  rw [div_lt_iff₀ (U.bounds F).low,mul_comm] at h
  exact ⟨u,v,h.trans_le (U.squeeze F v).1⟩

theorem straight : U.bend F 0 = 0 := by simp [bend,turn,turnRate]

theorem finite (k : Valid G u) (p : 0 < u) :
    (1/u)^2 - G.A G.p ≤ ((U.bounds F).hi*F.width)^2/(U.bend F u)^2 := by
  have v := angle_strict F.inner F.span (zero_valid _) k p
  have j := (U.comparison F (zero_valid _) k p).1
  rw [angle_zero] at v
  rw [U.straight,sub_zero] at j
  apply (F.finite k p).trans
  rw [← div_pow,← div_pow]
  apply pow_le_pow_left₀ (div_pos F.width_pos v).le
  rw [div_le_div_iff₀ v j]
  linarith only [mul_le_mul_of_nonneg_left (U.squeeze F k).2 F.width_pos.le]

def trace : Travel G where
  bend := U.bend F
  duration := U.duration F
  width := (U.bounds F).hi*F.width
  straight := U.straight F
  width_pos := mul_pos (U.bounds F).high F.width_pos
  continuous := U.continuous F
  unbounded := U.unbounded F
  comparison := U.comparison F
  finite := U.finite F

def co : Receiver G := ⟨U.trace F,F.ω,F.slower⟩
def counter : Receiver G := ⟨U.trace F,-F.ω,F.counter.slower⟩

def withMotion (d : ℝ) (n : ℕ) := F.clock*(U.co F).gap d n
def against (d : ℝ) (n : ℕ) := F.clock*(U.counter F).gap (2*π-d) n

theorem delays {d : ℝ} (h : d ∈ Icc 0 (2*π)) :
    Spacing (U.withMotion F d) F.longer ∧ Spacing (U.against F d) F.shorter := by
  refine ⟨(U.co F).spacing F.clock_pos h.1,?_⟩
  simpa only [against,Flash.shorter,counter,sub_neg_eq_add] using!
    (U.counter F).spacing F.clock_pos (sub_nonneg.mpr h.2)

end
end Theory.EventGeometry.Spherical.Radial.Factor
