import math.EventSpectralStability

/-!
# An error bound for the squared sine of the angular radius

The observable changes at most 3/2 times as much as the ratio of
tidal eigenvalues. Retain the actual scale of the larger eigenvalue
when bounding the effect of a force error.
-/
namespace Theory.EventGeometry.Orbital
noncomputable section
open Matrix Set

theorem orbiting_error {q r : ℝ} (h : q ∈ Ioo (0:ℝ) 1) (k : r ∈ Ioo (0:ℝ) 1) :
    |orbiting q - orbiting r| ≤ 3/2 * |q-r| := by
  let y := 1-q
  let z := 1-r
  have a : 0 < y := sub_pos.mpr h.2
  have b : 0 < z := sub_pos.mpr k.2
  have c : 0 < 1-y := by unfold y; linarith [h.1]
  have d : 0 < 1-z := by unfold z; linarith [k.1]
  let D := (1+y+y^2)*(1+z+z^2)
  have p : 0 < D := by unfold D; positivity
  have e : orbiting q - orbiting r = 3*(r-q)*(y+z+y*z)/D := by
    have g (x : ℝ) : 3-3*x+x^2 = 1+(1-x)+(1-x)^2 := by ring
    rw [orbiting,orbiting,g q,g r,div_sub_div _ _
      (show 1+y+y^2 ≠ 0 by positivity) (show 1+z+z^2 ≠ 0 by positivity)]
    unfold D y z
    ring
  have w : 2*(y+z+y*z) ≤ D := by
    unfold D
    linarith only [mul_pos c d,sq_nonneg (y-z),mul_pos (sq_pos_of_pos a) b,
      mul_pos a (sq_pos_of_pos b),mul_pos (sq_pos_of_pos a) (sq_pos_of_pos b)]
  rw [e,abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos p,
    abs_of_pos (by positivity : 0 < y+z+y*z),abs_sub_comm r,div_le_iff₀ p]
  linarith only [mul_le_mul_of_nonneg_left w (abs_nonneg (q-r))]

open scoped Matrix.Norms.Operator

namespace InFrame
variable {K L : Mat} {C D : Circle}

theorem extremes (a : InFrame K C) (b : InFrame L D) :
    C.b-D.b ≤ ‖K-L‖ ∧ (C.a+C.b)-(D.a+D.b) ≤ ‖K-L‖ := by
  obtain ⟨s,_,⟨x,n,r⟩,⟨y,m,l⟩⟩ := a.endpoints
  obtain ⟨t,v,_⟩ := b.endpoints
  have w : (K-L).IsSymm := by rw [IsSymm,transpose_sub,s.eq,t.eq]
  have i := abs_le.mp (rayleigh _ w x n)
  have j := abs_le.mp (rayleigh _ w y m)
  rw [sub_mulVec,dotProduct_sub,r] at i
  rw [sub_mulVec,dotProduct_sub,l] at j
  exact ⟨by linarith [(v y m).2],by linarith [(v x n).1]⟩

theorem ratio_error (a : InFrame K C) (b : InFrame L D) :
    |C.z - D.z| * C.b ≤ 3*‖K-L‖ := by
  obtain ⟨r,s⟩ := a.extremes b
  have u := b.extremes a
  rw [norm_sub_rev] at u
  have w : |C.b-D.b| ≤ ‖K-L‖ := abs_sub_le_iff.mpr ⟨r,u.1⟩
  have h : |C.a-D.a| ≤ 2*‖K-L‖ := by rw [abs_sub_le_iff]; constructor <;> linarith
  have c := (div_eq_iff C.b_pos.ne').mp C.quotient
  have d := (div_eq_iff D.b_pos.ne').mp D.quotient
  have k : (C.z-D.z)*C.b = (C.a-D.a) - D.z*(C.b-D.b) := by
    rw [c,d]; ring
  rw [← abs_of_pos C.b_pos,← abs_mul,k]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos D.hz]
  linarith only [h,w,mul_le_of_le_one_left (abs_nonneg (C.b-D.b)) D.z_lt.le]

theorem shadow_error (a : InFrame K C) (b : InFrame L D) :
    |Real.sin (C.radius C.rider)^2 - Real.sin (D.radius D.rider)^2| ≤
      9*‖K-L‖/(2*C.b) := by
  rw [C.rider_radius,D.rider_radius]
  apply (orbiting_error ⟨C.hz,C.z_lt⟩ ⟨D.hz,D.z_lt⟩).trans
  rw [le_div_iff₀ (mul_pos (by norm_num) C.b_pos)]
  linarith only [a.ratio_error b]

end InFrame
end
end Theory.EventGeometry.Orbital
