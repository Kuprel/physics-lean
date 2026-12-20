import math.EventSpanSecant

/-!
# The two observable bounds squeeze the true radial multiplier

Nearby stations bound the multiplier by slopes of the optical
deficit. A product of two continuous quantities controls how far
the slopes can miss. No continuity of a second derivative enters.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
noncomputable section
open Real Set Orbital Optics

open Filter Topology

variable {G : Exterior} {U : Factor G} {A B C : Flash G} {l u : ℝ}

def product (U : Factor G) (r : ℝ) := multiplier U r * size G r

theorem product_cont (U : Factor G) (B : Flash G) :
    ContinuousAt (product U) B.o := by
  have v := Ioi_mem_nhds (B.inner.trans B.span)
  have x := U.weight_cont.continuousAt v
  have y := (Factor.speed_continuous G (Optics.limit G)).continuousAt v
  exact (continuousAt_const.mul x).mul
    ((continuousAt_id.pow 2).mul (continuousAt_const.add y))

theorem near_lower (n : mono U) (s : A.s = B.s) (w : A.o < B.o)
    (m : l*size G B.o < product U A.o) :
    l < lower (point U A) (point U B) := by
  have d := (estimate n s w).2
  rw [upper,factor_eq] at d
  apply (mul_lt_mul_iff_left₀ (size_pos G B.outer)).mp
  rw [lower,factor_eq]
  rw [product] at m
  linarith only [m,mul_le_mul_of_nonneg_right d (size_pos G A.outer).le]

theorem near_upper (n : mono U) (s : B.s = C.s) (w : B.o < C.o)
    (m : product U C.o < u*size G B.o) :
    upper (point U B) (point U C) < u := by
  have d := (estimate n s w).1
  rw [lower,factor_eq] at d
  apply (mul_lt_mul_iff_left₀ (size_pos G B.outer)).mp
  rw [upper,factor_eq]
  rw [product] at m
  linarith only [m,mul_le_mul_of_nonneg_right d (size_pos G C.outer).le]

def separates (a b c : Point) (l u : ℝ) :=
  radius a < radius b ∧ radius b < radius c ∧ l < lower a b ∧ upper b c < u

theorem squeeze (n : mono U) (s : A.s = B.s) (v : B.s = C.s)
    (h : separates (point U A) (point U B) (point U C) l u) :
    multiplier U B.o ∈ Ioo l u :=
  ⟨h.2.2.1.trans_le (estimate n s h.1).1,(estimate n v h.2.1).2.trans_lt h.2.2.2⟩

theorem nearby (U : Factor G) (B : Flash G) (k : multiplier U B.o ∈ Ioo l u) :
    ∀ᶠ r in 𝓝 B.o, product U r ∈ Ioo (l*size G B.o) (u*size G B.o) :=
  (product_cont U B).tendsto.eventually (Ioo_mem_nhds
    (mul_lt_mul_of_pos_right k.1 (size_pos G B.outer))
    (mul_lt_mul_of_pos_right k.2 (size_pos G B.outer)))

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
