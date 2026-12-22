import math.AdSInflow

/-!
# Reconstructing A from the scalar energy on an annulus

Write f = sin²/cos⁴. Multiplying the radial constraint by the
integrating factor gives (f A exp(−δ))' = f' exp(−δ).
The lapse difference across an annulus then bounds A at its outside edge.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Set Filter Topology Real

variable {s : Evolution} {T t x y a b : ℝ}

def drop (s : Evolution) (t y x : ℝ) := s.δ (t,y) - s.δ (t,x)

theorem between (q : y ∈ interiorRadius) (p : x ∈ interiorRadius)
    {z : ℝ} (m : z ∈ Icc y x) : z ∈ interiorRadius :=
  ⟨q.1.trans_le m.1,m.2.trans_lt p.2⟩

variable (h : s.solves T) (u : t ∈ Icc (0:ℝ) T)
include h u

theorem drop_nonneg (q : y ∈ interiorRadius) (p : x ∈ interiorRadius) (l : y ≤ x) :
    0 ≤ drop s t y x := by
  have d : AntitoneOn (fun z => s.δ (t,z)) (Icc (0:ℝ) (π/2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := radial s.δ t) (convex_Icc _ _)
      (fun _ _ => (space_deriv (smooth_δ s) t _).continuousAt.continuousWithinAt)
      (fun _ _ => (space_deriv (smooth_δ s) t _).hasDerivWithinAt) ?_
    rw [interior_Icc]
    intro z hz
    rw [(constraints h u hz).2,neg_mul,neg_mul]
    have v := sn hz
    have w := co hz
    unfold energy
    exact neg_nonpos.mpr (by positivity)
  exact sub_nonneg.mpr (d (Ioo_subset_Icc_self q) (Ioo_subset_Icc_self p) l)

theorem integrating (p : x ∈ interiorRadius) :
    HasDerivAt (fun z => factor z * s.speed (t,z))
      (drift x*factor x * exp (-s.δ (t,x))) x := by
  apply ((factor_deriv p).mul (speed_deriv h u p)).congr_deriv
  rw [Evolution.speed]
  ring

theorem annulus (q : y ∈ interiorRadius) (p : x ∈ interiorRadius) (l : y < x) :
    ∃ z ∈ Ioo y x, factor x * s.A (t,x) =
      factor y * s.A (t,y) * exp (-drop s t y x) +
        (factor x - factor y) * exp (-drop s t z x) := by
  obtain ⟨z,m,g⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun r => factor r * s.speed (t,r)) (fun r => drift r*factor r * exp (-s.δ (t,r))) l
    (fun _ v => (integrating h u (between q p v)).continuousAt.continuousWithinAt)
    (fun _ v => integrating h u (between q p (Ioo_subset_Icc_self v)))
    factor (fun r => drift r * factor r)
    (fun _ v => (factor_deriv (between q p v)).continuousAt.continuousWithinAt)
    (fun _ v => factor_deriv (between q p (Ioo_subset_Icc_self v)))
  have o := coeff (between q p (Ioo_subset_Icc_self m))
  have e : factor x * s.speed (t,x) - factor y * s.speed (t,y) =
      (factor x - factor y) * exp (-s.δ (t,z)) := by
    apply mul_right_cancel₀ (mul_pos o.2.1 o.1).ne'
    linear_combination -g
  refine ⟨z,m,?_⟩
  simp only [Evolution.speed] at e
  have w (r : ℝ) : exp (-drop s t r x) = exp (-s.δ (t,r)) * exp (s.δ (t,x)) := by
    rw [← exp_add,drop,neg_sub,sub_eq_neg_add]
  rw [w,w]
  have f : exp (-s.δ (t,x)) * exp (s.δ (t,x)) = 1 := by
    rw [← exp_add,neg_add_cancel,exp_zero]
  linear_combination exp (s.δ (t,x)) * e - factor x * s.A (t,x) * f

theorem edge (q : y ∈ interiorRadius) (p : x ∈ interiorRadius) (l : y < x)
    (aa : 0 ≤ a) (lo : a * factor x ≤ factor x - factor y)
    (hi : factor x - factor y ≤ b * factor x) :
    a * exp (-drop s t y x) ≤ s.A (t,x) ∧
      s.A (t,x) ≤ exp (-drop s t y x) + b := by
  obtain ⟨z,m,e⟩ := annulus h u q p l
  have v := between q p (Ioo_subset_Icc_self m)
  have r := (coeff p).1
  have k := (coeff q).1
  have n := pos h u (Ioo_subset_Icc_self q)
  have g := exp_pos (-drop s t y x)
  have j := (mul_nonneg aa r.le).trans lo
  have o : exp (-drop s t y x) ≤ exp (-drop s t z x) := by
    apply exp_le_exp.mpr
    have f := drop_nonneg h u q v m.1.le
    unfold drop at *
    linarith only [f]
  have c := exp_le_one_iff.mpr (neg_nonpos.mpr (drop_nonneg h u v p m.2.le))
  constructor
  · apply le_of_mul_le_mul_left _ r
    rw [e]
    have a₁ := mul_le_mul lo o g.le j
    have a₂ := mul_pos (mul_pos k n) g
    linarith only [a₁,a₂]
  apply le_of_mul_le_mul_left _ r
  rw [e]
  have a₁ := (mul_le_of_le_one_right j c).trans hi
  have a₂ := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right k.le (A_le h u q)).trans
    (sub_nonneg.mp j)) g.le
  linarith only [a₁,a₂]

end
end Theory.AdSConcentration
