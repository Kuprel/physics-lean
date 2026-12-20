import math.EventFiniteLimit

/-!
# Finite certificates for an unlabelled middle orbit

At any pair of trial positions strictly outside a triple of
stations, the finite line tests eventually give the correct
strict signs. The number of comparisons stays fixed while
the chosen later gap varies.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse
noncomputable section
open Real Set Orbital Optics

open Filter Topology

variable {G : Exterior} {U : Factor G} {A B C : Flash G} {p q r : Pairs} {l u : ℝ}

theorem at_trial (h : Recorded p U A 0) (k : Recorded q U B 0)
    (v : 0 ≤ l) (w : height A l < height B l) :
    ∀ᶠ j in atTop, below (measured p j) (measured q j) l := by
  rw [height,height,div_lt_div_iff₀ (zero_lt_one.trans (above_one A))
    (zero_lt_one.trans (above_one B))] at w
  have m := ((top_limit k).const_mul (G.label A.x+l)).eventually_lt
    ((bottom_limit h).const_mul (G.label B.x+l)) w
  filter_upwards [m] with j hj
  exact ⟨v,by rwa [show (measured p j).high = G.label A.x by rw [reduced h],
    show (measured q j).low = G.label B.x by rw [reduced k]]⟩

private theorem trial {t : ℝ} (h : G.F A.x < G.line B.x A.x)
    (w : 0 ≤ (A.x-t)*(G.A A.x-G.A B.x)) :
    height A t < height B t := by
  rw [exact_line,exact_line,div_lt_div_iff_of_pos_right (G.rising _ G.hp.le)]
  have k := G.contact A.x
  unfold Exterior.line at *
  linarith only [k,h,w]

theorem encloses (h : Recorded p U A 0) (k : Recorded q U B 0) (n : Recorded r U C 0)
    (v : 0 ≤ l) (a : l < A.x) (b : A.x < B.x) (c : B.x < C.x) (d : C.x < u) :
    ∀ᶠ j in atTop, separates (measured p j) (measured q j) (measured r j) l u := by
  have y := G.hp.trans A.above
  have z := G.hp.trans B.above
  have e := G.hp.trans C.above
  have x := at_trial h k v (trial (G.strict_support y.le b).2
    (mul_nonneg (sub_nonneg.mpr a.le) (sub_nonneg.mpr (G.anti y.le z.le b).le)))
  have t := at_trial n k (G.p_pos.trans (C.above.trans d)).le
    (trial (G.strict_support z.le c).1 (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr d.le) (sub_nonpos.mpr (G.anti z.le e.le c).le)))
  filter_upwards [x,t] with j r s
  refine ⟨?_,?_,r,s⟩
  · rw [reduced h,reduced k]
    exact G.labels A.above.le B.above.le b
  · rw [reduced k,reduced n]
    exact G.labels B.above.le C.above.le c

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Sparse
