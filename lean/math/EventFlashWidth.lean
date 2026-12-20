import math.EventFlashRange

/-!
# A finite deflection bound

Using reciprocal areal radius as the second variable in Cauchy's
mean value theorem gives a single intermediate point. At that point
the optical potential is at most the peak. No expansion in a
winding number is needed.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Real Set

variable {G : Exterior} {u : ℝ}

namespace Flash
variable (F : Flash G)

def width := 1/F.s-1/F.o

theorem width_pos : 0 < F.width := sub_pos.mpr (one_div_lt_one_div_of_lt
  (radial_pos F.inner) F.span)

theorem width_lt : F.width < 1/F.s :=
  sub_lt_self _ (one_div_pos.mpr (radial_pos (F.inner.trans F.span)))

theorem width_sq : F.width^2 < 1/G.h := by
  have a := F.width_pos
  have k := pow_lt_pow_left₀ F.width_lt a.le (show 2 ≠ 0 by decide)
  rw [div_pow,one_pow] at k
  exact k.trans (one_div_lt_one_div_of_lt G.hh (inside F.inner))

theorem mean (h : Valid G u) :
    ∃ z ∈ Ioo F.s F.o, F.width*u = angle G F.s F.o u * speed G 1 u z := by
  let f := primitive (√G.h) (turnRate G u)
  have c := h.clear.turn
  have d (r : ℝ) (k : √G.h < r) : HasDerivAt f (turnRate G u r) r :=
    primitive_rate c k
  have q (r : ℝ) (k : √G.h < r) :
      HasDerivAt (fun x => -1/x) (1/r^2) r := by
    have e := radial_pos k
    apply ((hasDerivAt_const r (-1:ℝ)).div (hasDerivAt_id' r) e.ne').congr_deriv
    ring
  obtain ⟨z,b,m⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (turnRate G u) F.span
    (fun _ v => (d _ (F.inner.trans_le v.1)).continuousAt.continuousWithinAt)
    (fun _ v => d _ (F.inner.trans v.1)) (fun r => -1/r) (fun r => 1/r^2)
    (fun _ v => (q _ (F.inner.trans_le v.1)).continuousAt.continuousWithinAt)
    (fun _ v => q _ (F.inner.trans v.1))
  have p := F.inner.trans b.1
  have y := radial_pos p
  have g := h.clear.positive p
  have w : f F.o-f F.s = angle G F.s F.o u :=
    primitive_delta c F.inner (F.inner.trans F.span)
  rw [w,turnRate] at m
  refine ⟨z,b,?_⟩
  rw [width]
  field_simp at m ⊢
  linarith only [m]

theorem finite (h : Valid G u) (v : 0 < u) :
    (1/u)^2 - G.A G.p ≤ F.width^2 / angle G F.s F.o u ^ 2 := by
  obtain ⟨z,b,e⟩ := F.mean h
  have a := F.inner.trans b.1
  have k := (G.optical_maximum (inside a).le).1
  have w := angle_strict F.inner F.span (zero_valid _) h v
  rw [angle_zero] at w
  have l := congrArg (fun x : ℝ => x^2) e
  simp only [mul_pow,h.clear.square a,potential,one_pow] at l
  rw [le_div_iff₀ (by positivity),div_pow,one_pow]
  field_simp
  linarith only [l,mul_le_mul_of_nonneg_left k
    (sq_nonneg (angle G F.s F.o u * u))]

end Flash
end
end Theory.EventGeometry.Spherical.Optics
