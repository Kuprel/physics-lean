import math.EventRadialSite
import math.EventArcContinuity

/-!
# Deflection and travel in the independent radial metric

Both integrands acquire the same positive weight. It changes
the launch direction for a given winding. It does not change the
strict supporting-line inequality between time and angle.
-/
namespace Theory.EventGeometry.Spherical.Radial.Factor
noncomputable section
open Real Set Optics intervalIntegral

variable {G : Exterior} (U : Factor G) (F : Flash G) {u v r : ℝ}

def weight (r : ℝ) := (U.root r)⁻¹
def turn (u r : ℝ) := U.weight r * turnRate G u r
def time (u r : ℝ) := U.weight r * delayRate G u r
def bend (u : ℝ) := ∫ r in F.s..F.o, U.turn u r
def duration (u : ℝ) := ∫ r in F.s..F.o, U.time u r

theorem weight_pos (h : √G.h < r) : 0 < U.weight r := inv_pos.mpr (U.root_pos h)

theorem weight_cont : ContinuousOn U.weight (Ioi (√G.h)) := by
  intro x h
  exact (((U.deriv x h).continuousAt.sqrt).inv₀ (U.root_pos h).ne').continuousWithinAt

theorem turn_cont (k : Clear G 1 u (√G.h)) : ContinuousOn (U.turn u) (Ioi (√G.h)) :=
  U.weight_cont.mul k.turn

theorem time_cont (k : Clear G 1 u (√G.h)) : ContinuousOn (U.time u) (Ioi (√G.h)) :=
  U.weight_cont.mul k.delay

theorem continuous (h : Valid G v) :
    ContinuousOn (U.bend F) (Icc 0 v) ∧ ContinuousOn (U.duration F) (Icc 0 v) := by
  have w : ContinuousOn (fun p : ℝ × ℝ => U.weight p.2) (Icc 0 v ×ˢ Icc F.s F.o) :=
    U.weight_cont.comp continuousOn_snd (fun _ t => F.inner.trans_le t.2.1)
  have y := h.clear.joint (o:=F.o) F.inner
  exact ⟨integrate_arc (f:=U.turn) F.span.le h.1 (w.mul y.1),
    integrate_arc (f:=U.time) F.span.le h.1 (w.mul y.2)⟩

theorem support (a : Valid G u) (b : Valid G v) (k : u ≠ v) :
    u*(U.bend F v-U.bend F u) < U.duration F v-U.duration F u := by
  have z {x : ℝ} (l : Valid G x) :
      ContinuousOn (fun r => U.time x r-u*U.turn x r) (Icc F.s F.o) :=
    ((U.time_cont l.clear).sub
      (continuousOn_const.mul (U.turn_cont l.clear))).mono (below_arc F.inner)
  have e {x : ℝ} (l : Valid G x) : (∫ r in F.s..F.o, U.time x r-u*U.turn x r) =
      U.duration F x-u*U.bend F x := by
    rw [integral_sub (g:=fun r => u*U.turn x r)
      (((U.time_cont l.clear).mono (below_arc F.inner)).intervalIntegrable_of_Icc F.span.le)
      (((continuousOn_const.mul (U.turn_cont l.clear)).mono
        (below_arc F.inner)).intervalIntegrable_of_Icc F.span.le),integral_const_mul]
    rfl
  have p (r : ℝ) (h : √G.h < r) :
      U.time u r-u*U.turn u r < U.time v r-u*U.turn v r := by
    unfold time turn
    linarith only [mul_lt_mul_of_pos_left (support_strict h a b k) (U.weight_pos h)]
  have m := integral_lt_integral_of_continuousOn_of_le_of_exists_lt F.span (z a) (z b)
    (fun _ q => (p _ (F.inner.trans q.1)).le)
    ⟨F.s,left_mem_Icc.mpr F.span.le,p _ F.inner⟩
  rw [e a,e b] at m
  linarith only [m]

theorem comparison (a : Valid G u) (b : Valid G v) (k : u < v) :
    0 < U.bend F v - U.bend F u ∧
    u*(U.bend F v-U.bend F u) < U.duration F v-U.duration F u ∧
    U.duration F v-U.duration F u < v*(U.bend F v-U.bend F u) := by
  have m := U.support F a b k.ne
  have n := U.support F b a k.ne'
  refine ⟨?_,m,by linarith only [n]⟩
  apply pos_of_mul_pos_left _ (sub_pos.mpr k).le
  linarith only [m,n]

end
end Theory.EventGeometry.Spherical.Radial.Factor
