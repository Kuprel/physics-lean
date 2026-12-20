import math.WilsonFluxDrop

/-!
# Finite scale control of the first weighted drop

W = Y'' is the axial curvature. Its logarithmic decay H = -W'/W
controls both the sign of the angular expression and its size relative
to the axial signal at the *same* time. A common mean value point for
two second differences avoids a comparison across different times.
-/

set_option autoImplicit false

namespace Theory.WilsonInvariant.Data
noncomputable section
open Set Filter Topology Real

variable {t s r w : ℝ}

variable (A : Data)

def curvatureRate (r : ℝ) := A.third r / A.second r

theorem radialK_eq (r : ℝ) : A.radialK r = A.second r + A.radialQ r := by
  rw [A.second_eq_radial,radialK]; ring

theorem radialK_bounds (p : 0 < r) :
    A.second r ≤ A.radialK r ∧ 7*A.radialK r ≤ 8*A.second r := by
  rw [A.radialK_eq,A.second_eq_radial]
  constructor <;> linarith only [A.radialQ_nonneg p,A.subharmonic r p]

theorem third_eq (p : 0 < r) : r*A.third r = r*A.B r + 7*A.radialK r := by
  rw [third,A.radialK_eq,radialQ]
  field_simp
  ring

theorem rate_floor (v : 0 < A.second r) (p : 0 < r) : 7 ≤ r*A.curvatureRate r := by
  rw [curvatureRate,← mul_div_assoc,le_div_iff₀ v,A.third_eq p]
  linarith only [(A.radialK_bounds p).1,mul_nonneg p.le (A.decline p)]

theorem curvatureRate_pos (v : 0 < A.second r) (p : 0 < r) :
    0 < A.curvatureRate r :=
  pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) (A.rate_floor v p)) p.le

theorem curvature_log (v : 0 < A.second r) (p : 0 < r) :
    HasDerivAt (fun z => log (A.second z)) (-A.curvatureRate r) r := by
  rw [curvatureRate,← neg_div]
  exact (A.d_second p).log v.ne'

theorem bend_eq (v : 0 < A.second r) (p : 0 < r) (w : ℝ) :
    A.angularBend r w =
      (5 - w*(1-w)*(r*A.curvatureRate r))*A.second r - w*(7-3*w)*A.radialK r := by
  unfold angularBend curvatureRate
  rw [← sub_eq_iff_eq_add.mpr (A.third_eq p),A.radialK_eq]
  field_simp
  ring

theorem bend_bounds (v : 0 < A.second r) (p : 0 < r) (b : w ∈ Icc (0:ℝ) 1) :
    (5 - 8*w - w*(r*A.curvatureRate r))*A.second r ≤ A.angularBend r w ∧
    A.angularBend r w ≤
      (5 - w*(7-3*w) - w*(1-w)*(r*A.curvatureRate r))*A.second r := by
  have j := A.radialK_bounds p
  have c : 0 ≤ w*(7-3*w) := mul_nonneg b.1 (by linarith only [b.2])
  rw [A.bend_eq v p]
  constructor
  · have h := mul_nonneg (sq_nonneg w)
      (mul_pos (mul_pos p (A.curvatureRate_pos v p)) v).le
    linarith only [h,mul_le_mul_of_nonneg_left j.2 b.1,
      mul_nonneg (sq_nonneg w) (v.le.trans j.1)]
  linarith only [mul_le_mul_of_nonneg_left j.1 c]

theorem slope_mvt (p : 0 < t) (a : ℝ) :
    ∃ u ∈ Ioo t (t+2), change A.X t - a*change A.Y t =
      A.third u - a*A.second u := by
  have j (u : ℝ) (h : t ≤ u) : HasDerivAt (fun z => A.X z - a*A.Y z)
      (-A.second u - a*(-A.X u)) u :=
    (A.dx u (p.trans_le h)).sub ((A.dy u (p.trans_le h)).const_mul a)
  have k (u : ℝ) (h : t ≤ u) : HasDerivAt (fun z => -A.second z - a*(-A.X z))
      (A.third u - a*A.second u) u := by
    simpa only [neg_neg,second] using! (A.d_second (p.trans_le h)).neg.sub
      ((A.dx u (p.trans_le h)).neg.const_mul a)
  obtain ⟨u,d,e⟩ := triple_mvt j k
  refine ⟨u,d,?_⟩
  rw [← e]; unfold change; ring

theorem bend_mvt (p : 0 < t) (q : 0 < s) (a : ℝ) :
    ∃ u ∈ Ioo t (t+2), change (A.fluxCore s) t + a*change A.Y t =
      A.angularBend (radius s u) (s^2/radius s u ^ 2) + a*A.second u := by
  have j (u : ℝ) (h : t ≤ u) : HasDerivAt (fun z => A.fluxCore s z + a*A.Y z)
      (A.fluxFirst s u + a*(-A.X u)) u :=
    (A.fluxCore_diff q u).add ((A.dy u (p.trans_le h)).const_mul a)
  have k (u : ℝ) (h : t ≤ u) : HasDerivAt (fun z => A.fluxFirst s z + a*(-A.X z))
      (A.angularBend (radius s u) (s^2/radius s u ^ 2) + a*A.second u) u := by
    simpa only [neg_neg,second] using! (A.fluxFirst_diff q u).add
      ((A.dx u (p.trans_le h)).neg.const_mul a)
  obtain ⟨u,d,e⟩ := triple_mvt j k
  refine ⟨u,d,?_⟩
  rw [← e]; unfold change; ring

theorem radius_ge (s : ℝ) (p : 0 < t) : t ≤ radius s t := by
  have k : 0 < radius s t := by unfold radius; positivity
  rw [← sq_le_sq₀ p.le k.le,radius_sq]
  exact le_add_of_nonneg_left (sq_nonneg s)

theorem angle_mem (s : ℝ) (p : 0 < t) : s^2/radius s t ^ 2 ∈ Icc (0:ℝ) 1 := by
  have k := p.trans_le (radius_ge s p)
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  rw [radius_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem radius_upper (s t : ℝ) :
    2*t*(radius s t - t) ≤ s^2 := by
  nlinarith only [radius_sq s t,sq_nonneg (radius s t - t)]

variable (pos : ∀ r, 0 < r → 0 < A.second r)
  (anti : AntitoneOn A.curvatureRate (Ioi 0))

include pos anti in
theorem second_compare (p : 0 < t) (h : t ≤ s) (b : s ≤ r) :
    exp (-(A.curvatureRate t * (r-s))) * A.second s ≤ A.second r := by
  have q := p.trans_le h
  have d := q.trans_le b
  have y : -(A.curvatureRate t * (r-s)) ≤ log (A.second r) - log (A.second s) := by
    rcases b.eq_or_lt with e|e
    · rw [e,sub_self,sub_self,mul_zero,neg_zero]
    obtain ⟨u,j,k⟩ := exists_hasDerivAt_eq_slope (fun x => log (A.second x))
      (fun x => -A.curvatureRate x) e
      (fun x a => (A.curvature_log (pos _ (q.trans_le a.1))
        (q.trans_le a.1)).continuousAt.continuousWithinAt)
      (fun x a => A.curvature_log (pos _ (q.trans a.1)) (q.trans a.1))
    rw [← (eq_div_iff (sub_pos.mpr e).ne').mp k,neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (anti p (q.trans j.1) (h.trans j.1.le))
      (sub_nonneg.mpr b))
  rw [← log_div (pos _ d).ne' (pos _ q).ne'] at y
  exact (le_div_iff₀ (pos _ q)).mp ((exp_le_exp.mpr y).trans_eq
    (exp_log (div_pos (pos _ d) (pos _ q))))

include pos anti in
theorem core_necessary (p : 0 < t) (q : 0 < s) (h : change (A.fluxCore s) t < 0) :
    5 < s^2/t * (A.curvatureRate t + 8/t) := by
  obtain ⟨u,j,k⟩ := A.core_bend q t
  have a := p.trans j.1
  let z := radius s u
  have b : t ≤ z := j.1.le.trans (radius_ge s a)
  have v := p.trans_le b
  have d := (A.bend_bounds (pos _ v) v (angle_mem s a)).1.trans_lt (k.symm.trans_lt h)
  have e := neg_of_mul_neg_left d (pos _ v).le
  have f : 5 < s^2/z * (A.curvatureRate z + 8/z) := by
    rw [show s^2/z * (A.curvatureRate z + 8/z) =
      8*(s^2/z^2) + (s^2/z^2)*(z*A.curvatureRate z) by field_simp; ring]
    change 5 - 8*(s^2/z^2) - (s^2/z^2)*(z*A.curvatureRate z) < 0 at e
    linarith only [e]
  exact f.trans_le (mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg s) p b)
    (add_le_add (anti p v b) (div_le_div_of_nonneg_left (by norm_num) p b))
    (add_nonneg (A.curvatureRate_pos (pos _ v) v).le (by positivity)) (by positivity))

include pos in
theorem bend_negative (p : 0 < r) (b : w ∈ Icc (0:ℝ) 1)
    (h : 5 < w*(1-w)*(r*A.curvatureRate r)) :
    A.angularBend r w < 0 := by
  apply (A.bend_bounds (pos _ p) p b).2.trans_lt
  apply mul_neg_of_neg_of_pos _ (pos _ p)
  linarith only [h,mul_nonneg b.1 (show 0 ≤ 7-3*w by linarith only [b.2])]

include pos in
theorem bend_margin (p : 0 < r) (a : 0 ≤ w) (b : w ≤ 2/3)
    (h : 11/2 ≤ w*(r*A.curvatureRate r)) :
    A.angularBend r w ≤ -(A.second r / 7) := by
  have y := (A.bend_bounds (pos _ p) p ⟨a,by linarith only [b]⟩).2
  apply y.trans
  rw [show -(A.second r / 7) = -(1/7)*A.second r by ring]
  apply mul_le_mul_of_nonneg_right _ (pos _ p).le
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 1-w by linarith only [b]),
    mul_le_mul_of_nonneg_right b a,b]

/-- A time at which the scaled logarithmic derivative is close to its
infimum on the remaining tail. The factor 19/20 leaves room for rounding. -/
def StableTime (t : ℝ) : Prop :=
  ∀ r, t ≤ r → 19/20*((t+2)*A.curvatureRate t) ≤ r*A.curvatureRate r

def searchRadius (t : ℝ) :=
  min (t+2) (sqrt (12*t/A.curvatureRate t))

include pos in
theorem search_bounds (p : 0 < t) :
    0 < A.searchRadius t ∧ A.searchRadius t ≤ t+2 ∧
      A.searchRadius t ^ 2 * A.curvatureRate t ≤ 12*t ∧
      (A.searchRadius t = t+2 ∨ A.searchRadius t ^ 2 * A.curvatureRate t = 12*t) := by
  have v := A.curvatureRate_pos (pos _ p) p
  let s := sqrt (12*t/A.curvatureRate t)
  have q : 0 < s := by unfold s; positivity
  have e : s^2*A.curvatureRate t = 12*t := by
    unfold s
    rw [sq_sqrt (by positivity),div_mul_cancel₀ _ v.ne']
  have k := lt_min (show 0 < t+2 by positivity) q
  refine ⟨k,min_le_left _ _,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ k.le (min_le_right _ _) 2)
      v.le).trans_eq e
  unfold searchRadius
  rcases le_total (t+2) s with l|l
  · exact Or.inl (min_eq_left l)
  exact Or.inr (by rw [min_eq_right l]; exact e)

include pos in
theorem stable_bend (a : 100 ≤ t) (h : A.StableTime t) {u : ℝ} (k : u ∈ Ioo t (t+2)) :
    let s := A.searchRadius t
    A.angularBend (radius s u) (s^2 / radius s u ^ 2) ≤ -(A.second (radius s u) / 7) := by
  have p : 0 < t := by linarith
  obtain ⟨q,b,_,e⟩ := A.search_bounds pos p
  let s := A.searchRadius t
  let z := radius s u
  have d : 0 < s := q
  have v := p.trans k.1
  have f : 0 < z := radius_pos d u
  have l : z^2 = s^2 + u^2 := radius_sq s u
  have i := pow_le_pow_left₀ v.le k.2.le 2
  have g := pow_le_pow_left₀ d.le b 2
  have m : s^2/z^2 ≤ 2/3 := by
    rw [div_le_iff₀ (by positivity),l]
    linarith only [pow_le_pow_left₀ d.le (show s ≤ 4/3*u by linarith only [b,a,k.1]) 2,
      sq_nonneg u]
  rcases e with e|e
  · apply (A.cone_bend f (w:=s^2/z^2) _ (by linarith only [m])).2
    · rw [le_div_iff₀ (by positivity),l]
      change s = _ at e
      rw [e]
      linarith only [i]
    rw [le_div_iff₀ (by positivity),l]
    change s = _ at e
    rw [e]
    linarith only [i,sq_nonneg (t+2)]
  apply A.bend_margin pos f (by positivity) m
  have j := mul_le_mul_of_nonneg_left (h z (k.1.le.trans (radius_ge _ v))) (sq_nonneg s)
  change s^2 * _ = _ at e
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [j,congrArg (fun x => (t+2)*x) e,l,g,i,
    mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ t+2 by positivity),p]

include pos anti in
/-- The margin is relative to the second difference at the original
time. The comparison of W at u and at its displaced radius costs at
most exp(6), even when the limiting exponential rate is zero. -/
theorem stable_core (a : 100 ≤ t) (h : A.StableTime t) :
    change (A.fluxCore (A.searchRadius t)) t ≤ -(exp (-6)/7*change A.Y t) := by
  have p : 0 < t := by linarith
  obtain ⟨q,_,e,_⟩ := A.search_bounds pos p
  obtain ⟨u,k,b⟩ := A.bend_mvt p q (exp (-6)/7)
  have d := p.trans k.1
  let s := A.searchRadius t
  let z := radius s u
  have m := radius_ge s d
  have v : 2*t*(z-u) ≤ s^2 := by
    apply le_trans _ (radius_upper s u)
    exact mul_le_mul_of_nonneg_right (by linarith only [k.1]) (sub_nonneg.mpr m)
  have j : A.curvatureRate t * (z-u) ≤ 6 := by
    apply le_of_mul_le_mul_left _ p
    linarith only [mul_le_mul_of_nonneg_right v (A.curvatureRate_pos (pos _ p) p).le,e]
  have f : exp (-6) * A.second u ≤ A.second z :=
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg j)) (pos _ d).le).trans
      (A.second_compare pos anti p k.1.le m)
  have c := A.stable_bend pos a h k
  dsimp only [s,z] at f
  dsimp only at c
  linarith only [c,b,f]

end
end Theory.WilsonInvariant.Data
