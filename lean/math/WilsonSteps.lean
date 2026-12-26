import math.WilsonUltraviolet

/-!
# Radial derivatives of the unit increment

Bound the transverse second moment of an increment using only nearby
increment variances, without dividing by their decay rate.
-/

set_option autoImplicit false

namespace Theory.WilsonInvariant
noncomputable section
open Filter Topology Set WilsonRadial WilsonLaplace

variable {f d : ℝ → ℝ} {t : ℝ}

def stepDown (f : ℝ → ℝ) (t : ℝ) := f t - f (t+1)

def change (f : ℝ → ℝ) (t : ℝ) := f t - 2*f (t+1) + f (t+2)

theorem step_eq (f : ℝ → ℝ) (t : ℝ) : stepDown (stepDown f) t = change f t := by
  simp only [stepDown,change,show t+1+1 = t+2 by ring]
  ring

theorem step_deriv (h : ∀ s, 0 < s → HasDerivAt f (-d s) s) (p : 0 < t) :
    HasDerivAt (stepDown f) (-stepDown d t) t := by
  have a := (h _ p).sub ((h (t+1) (by positivity)).comp t ((hasDerivAt_id' t).add_const 1))
  simpa only [mul_one,stepDown,neg_sub'] using! a

theorem step_falls (h : ∀ s, 0 < s → HasDerivAt f (-d s) s)
    (e : AntitoneOn d (Ioi 0)) : AntitoneOn (stepDown f) (Ioi 0) := by
  apply decreasing (d:=fun s => -stepDown d s) (fun _ p => step_deriv h p)
  intro s p
  exact neg_nonpos.mpr (sub_nonneg.mpr (e p (by simp; linarith) (lt_add_one _).le))

theorem step_bounds (h : ∀ s, 0 < s → HasDerivAt f (-d s) s)
    (e : AntitoneOn d (Ioi 0)) (p : 0 < t) : d (t+1) ≤ stepDown f t ∧ stepDown f t ≤ d t := by
  obtain ⟨x,u,v⟩ := exists_hasDerivAt_eq_slope f (fun s => -d s) (lt_add_one t)
    (fun y b => (h y (p.trans_le b.1)).continuousAt.continuousWithinAt)
    (fun y b => h y (p.trans b.1))
  simp only [add_sub_cancel_left,div_one] at v
  have z : stepDown f t = d x := by unfold stepDown; linarith
  rw [z]
  exact ⟨e (p.trans u.1) (by simp;linarith) u.2.le,e p (p.trans u.1) u.1.le⟩

theorem change_bounds (h : ∀ s, 0 < s → HasDerivAt f (-d s) s)
    (e : AntitoneOn (stepDown d) (Ioi 0)) (p : 0 < t) :
    stepDown d (t+1) ≤ change f t ∧ change f t ≤ stepDown d t := by
  rw [← step_eq]
  exact step_bounds (fun _ a => step_deriv h a) e p

theorem change_deriv (h : ∀ s, 0 < s → HasDerivAt f (-d s) s) (p : 0 < t) :
    HasDerivAt (change f) (-change d t) t := by
  simpa only [show stepDown (stepDown f) = change f from funext (step_eq f),step_eq] using
    step_deriv (d:=stepDown d) (f:=stepDown f) (fun _ a => step_deriv h a) p

namespace Data

variable (A : Data)

theorem shift_falls : AntitoneOn (stepDown A.X) (Ioi 0) :=
  step_falls A.dx A.second_falls

theorem increment_bounds (p : 0 < t) :
    stepDown A.X (t+1) ≤ change A.Y t ∧ change A.Y t ≤ stepDown A.X t :=
  change_bounds A.dy A.shift_falls p

theorem curvature_bounds (p : 0 < t) :
    A.second (t+2) ≤ change A.Y t ∧ change A.Y t ≤ A.second t := by
  have a := step_bounds A.dx A.second_falls p
  have c := step_bounds A.dx A.second_falls (show 0 < t+1 by positivity)
  rw [show t+1+1 = t+2 by ring] at c
  exact ⟨c.1.trans (A.increment_bounds p).1,(A.increment_bounds p).2.trans a.2⟩

theorem curvature_nonneg (p : 0 < t) : 0 ≤ A.second t :=
  add_nonneg (A.subharmonic _ p) (mul_nonneg (by positivity) (A.down _ p))

theorem increment_nonneg (p : 0 < t) : 0 ≤ change A.Y t :=
  (A.curvature_nonneg (by positivity : 0 < t+2)).trans (A.curvature_bounds p).1


def third (t : ℝ) := A.B t + 7/t*A.second t + 7/t^2*A.X t

theorem d_second (p : 0 < t) : HasDerivAt A.second (-A.third t) t := by
  have e := (A.dl t p).add (((hasDerivAt_const t (7:ℝ)).div
    (hasDerivAt_id' t) p.ne').mul (A.dx t p))
  convert e using 1 <;> try rfl
  unfold third second
  simp only [Pi.div_apply]
  field_simp
  ring

theorem third_falls : AntitoneOn A.third (Ioi 0) := by
  have c : AntitoneOn A.B (Ioi 0) :=
    decreasing A.db fun r p => neg_nonpos.mpr
      (add_nonneg (A.second_pos p) (mul_nonneg (by positivity) (A.decline p)))
  intro r b s d h
  have p := mem_Ioi.mp b
  exact add_le_add (add_le_add (c b d h) (mul_le_mul
    (div_le_div_of_nonneg_left (by norm_num) p h) (A.second_falls b d h)
    (A.curvature_nonneg d) (by positivity))) (mul_le_mul
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ p.le h 2))
      (A.x_falls b d h) (A.down _ d) (by positivity))

theorem change_x_falls : AntitoneOn (change A.X) (Ioi 0) := by
  rw [show change A.X = stepDown (stepDown A.X) from (funext (step_eq A.X)).symm]
  exact step_falls (fun _ p => step_deriv A.dx p) (step_falls (fun _ p => A.d_second p)
    A.third_falls)

theorem shift_derivative (p : 0 < t) :
    change A.X (t+1) ≤ stepDown (change A.Y) t ∧
      stepDown (change A.Y) t ≤ change A.X t :=
  step_bounds (fun _ a => change_deriv A.dy a) A.change_x_falls p



def spatialSecond (t : ℝ) := 7/t * A.X t

def spatialFourth (t : ℝ) := 63/t^2 * (A.second t + A.X t/t)

theorem spatial_split (p : 0 < t) :
    t * change A.spatialSecond t =
      7 * change A.X t + 14/(t+1) * stepDown A.X (t+1) +
      2/(t+1) * A.spatialSecond (t+2) := by
  unfold change stepDown spatialSecond
  rw [show t+1+1 = t+2 by ring]
  field_simp
  ring

theorem spatial_bounds (p : 0 < t) :
    7 * stepDown (change A.Y) t ≤ t * change A.spatialSecond t ∧
    (1 < t → t * change A.spatialSecond t ≤
      7 * stepDown (change A.Y) (t-1) + 16/(t+1) * change A.Y t) := by
  have q : 0 < t+2 := by positivity
  have b : 0 ≤ A.spatialSecond (t+2) := mul_nonneg (by positivity) (A.down _ q)
  have c : A.spatialSecond (t+2) ≤ change A.Y t :=
    (le_add_of_nonneg_left (A.subharmonic _ q)).trans (A.curvature_bounds p).1
  have d : 0 ≤ stepDown A.X (t+1) := sub_nonneg.mpr
    (A.x_falls (show 0 < t+1 by positivity) (show 0 < t+1+1 by positivity) (lt_add_one _).le)
  rw [A.spatial_split p]
  constructor
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) b)
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (A.shift_derivative p).2
      (by norm_num)) (mul_nonneg (by positivity) d)
  intro u
  have e := (A.shift_derivative (sub_pos.mpr u)).1
  rw [sub_add_cancel] at e
  rw [add_assoc,show (16:ℝ)/(t+1) = 14/(t+1) + 2/(t+1) by ring,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left e (by norm_num)) (add_le_add
    (mul_le_mul_of_nonneg_left (A.increment_bounds p).1 (by positivity))
    (mul_le_mul_of_nonneg_left c (by positivity)))


theorem spatial_fourth_bound (p : 0 < t) :
    0 ≤ A.spatialFourth t ∧ t^2 * A.spatialFourth t ≤ 72 * A.second t := by
  have a := A.curvature_nonneg p
  have b := A.down t p
  have c : 7 * (A.X t / t) ≤ A.second t := by
    rw [← mul_div_assoc,← div_mul_eq_mul_div]
    exact le_add_of_nonneg_left (A.subharmonic _ p)
  unfold spatialFourth
  refine ⟨by positivity,?_⟩
  rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]
  linarith

theorem fourth_change (p : 0 < t) :
    t^2 * change A.spatialFourth t ≤ 144 * A.second t := by
  have u : 0 < t+2 := by positivity
  have d := A.spatial_fourth_bound u
  have h : t^2 * A.spatialFourth (t+2) ≤ 72 * A.second t :=
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ p.le (by linarith : t ≤ t+2) 2) d.1).trans
        (d.2.trans (mul_le_mul_of_nonneg_left (A.second_falls p u (by linarith)) (by norm_num)))
  unfold change
  linarith only [h,(A.spatial_fourth_bound p).2,mul_nonneg (sq_nonneg t)
    (A.spatial_fourth_bound (show 0 < t+1 by positivity)).1]


theorem change_y_falls : AntitoneOn (change A.Y) (Ioi 0) := by
  rw [show change A.Y = stepDown (stepDown A.Y) from (funext (step_eq A.Y)).symm]
  exact step_falls (fun _ p => step_deriv A.dy p) A.shift_falls

theorem even_spatial (p : 0 < t) :
    7/2 * (change A.Y t - change A.Y (t+2)) ≤ t * change A.spatialSecond t ∧
    (2 < t → t * change A.spatialSecond t ≤
      7 * (change A.Y (t-2) - change A.Y t) + 16/(t+1) * change A.Y t) := by
  have k := A.spatial_bounds p
  constructor
  · have a := (A.shift_derivative p).1
    have b := (A.shift_derivative (show 0 < t+1 by positivity)).2
    unfold stepDown at a b
    rw [show t+1+1 = t+2 by ring] at b
    apply le_trans _ k.1
    unfold stepDown
    linarith only [a,b]
  intro q
  apply (k.2 (by linarith)).trans
  apply add_le_add_left
  rw [stepDown,sub_add_cancel]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right
    (A.change_y_falls (show 0 < t-2 by linarith) (show 0 < t-1 by linarith)
      (show t-2 ≤ t-1 by linarith)) _) (by norm_num)


end Data

end
end Theory.WilsonInvariant
