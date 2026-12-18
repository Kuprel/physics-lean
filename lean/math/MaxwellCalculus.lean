import math.MaxwellComponents

/-!
# Spacetime vector calculus for Maxwell evolution

All differential operators below act on genuine smooth functions on
four-dimensional spacetime. Derivatives in space and time commute.
-/

namespace Theory.Electrodynamics
noncomputable section
open Retarded Poynting MaxwellPotential
open scoped ContDiff

def Regular (E : Field) := ∀ i, ContDiff ℝ ∞ (E i)
def diff (u : Event) (E : Field) : Field := fun i => dir u (E i)
def grad (f : Scalar) : Field := fun i => dir (axis i) f
def lap (f : Scalar) := div (grad f)

variable {E B : Field} {f g : Scalar}

theorem dir_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (u) :
    dir u (f+g) = dir u f + dir u g := by
  funext x
  simp only [dir,fderiv_add (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x),add_apply,Pi.add_apply]

theorem dir_product (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (u x) :
    dir u (f*g) x = dir u f x * g x + f x * dir u g x := by
  have h := ((hf.differentiable (by simp) x).hasFDerivAt).mul
    (hg.differentiable (by simp) x).hasFDerivAt
  simp only [dir,h.fderiv,add_apply,smul_apply,smul_eq_mul]
  ring

theorem time_derivative (hf : ContDiff ℝ ∞ f) (y : Space) (t : ℝ) :
    HasDerivAt (fun s => f (s,y)) (dir T f (t,y)) t :=
  (dx_spec (H := f) (x := t) (t := y) hf.contDiffAt).hasDerivAt

theorem constant_time (hf : ContDiff ℝ ∞ f) (hz : dir T f = 0) (y : Space) (a b : ℝ) :
    f (a,y) = f (b,y) := by
  have d (t) := time_derivative hf y t
  simp only [hz,Pi.zero_apply] at d
  exact is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) a b

theorem Regular.add (he : Regular E) (hb : Regular B) : Regular (E+B) :=
  fun i => (he i).add (hb i)
theorem Regular.sub (he : Regular E) (hb : Regular B) : Regular (E-B) :=
  fun i => (he i).sub (hb i)
theorem Regular.neg (he : Regular E) : Regular (-E) := fun i => (he i).neg
theorem Regular.diff (he : Regular E) (u : Event) : Regular (diff u E) :=
  fun i => smooth_dir u (he i)
theorem Regular.rot (he : Regular E) : Regular (rot E) :=
  fun i => (smooth_dir _ (he (i+2))).sub (smooth_dir _ (he (i+1)))
theorem Regular.div (he : Regular E) : ContDiff ℝ ∞ (div E) := by
  rw [Electrodynamics.div,Fin.sum_univ_three]
  exact ((smooth_dir _ (he 0)).add (smooth_dir _ (he 1))).add (smooth_dir _ (he 2))

theorem dir_div (he : Regular E) (u) :
    dir u (div E) = div (diff u E) := by
  unfold div
  rw [Fin.sum_univ_three,Fin.sum_univ_three,
    dir_add (f := dir (axis 0) (E 0) + dir (axis 1) (E 1))
      ((smooth_dir _ (he 0)).add (smooth_dir _ (he 1))) (smooth_dir _ (he 2)),
    dir_add (smooth_dir _ (he 0)) (smooth_dir _ (he 1))]
  simp only [diff,commute (he _) u]

theorem diff_rot (he : Regular E) (u) : diff u (rot E) = rot (diff u E) := by
  funext i
  change dir u (dir _ _ - dir _ _) = _
  rw [dir_sub (smooth_dir _ (he (i+2))) (smooth_dir _ (he (i+1))),
    commute (he (i+2)) u,commute (he (i+1)) u]
  rfl

theorem div_add (he : Regular E) (hb : Regular B) : div (E+B) = div E + div B := by
  simp only [div,Pi.add_apply,dir_add (he _) (hb _),Finset.sum_add_distrib]
theorem div_sub (he : Regular E) (hb : Regular B) : div (E-B) = div E - div B := by
  simp only [div,Pi.sub_apply,Retarded.dir_sub (he _) (hb _),Finset.sum_sub_distrib]
theorem div_neg (E : Field) : div (-E) = -div E := by
  simp only [div,Pi.neg_apply,dir_opp,Finset.sum_neg_distrib]

theorem rot_add (he : Regular E) (hb : Regular B) : rot (E+B) = rot E + rot B := by
  funext i x
  simp only [rot,Pi.add_apply,dir_add (he _) (hb _)]
  ring
theorem rot_sub (he : Regular E) (hb : Regular B) : rot (E-B) = rot E - rot B := by
  funext i x
  simp only [rot,Pi.sub_apply,Retarded.dir_sub (he _) (hb _)]
  ring
theorem rot_neg (E : Field) : rot (-E) = -rot E := by
  funext i x
  simp only [rot,Pi.neg_apply,dir_opp]
  ring

theorem div_rot (he : Regular E) : div (rot E) = 0 := by
  have d (i j k : Fin 3) : dir (axis i) (fun x =>
      dir (axis j) (E k) x - dir (axis k) (E j) x) =
      dir (axis i) (dir (axis j) (E k)) - dir (axis i) (dir (axis k) (E j)) :=
    dir_sub (smooth_dir _ (he k)) (smooth_dir _ (he j)) _
  rw [div,Fin.sum_univ_three]
  change dir (axis 0) (fun x => dir (axis 1) (E 2) x - dir (axis 2) (E 1) x) +
    dir (axis 1) (fun x => dir (axis 2) (E 0) x - dir (axis 0) (E 2) x) +
    dir (axis 2) (fun x => dir (axis 0) (E 1) x - dir (axis 1) (E 0) x) = 0
  rw [d,d,d,commute (he 2) (axis 0),commute (he 1) (axis 0),commute (he 0) (axis 1)]
  abel

theorem rot_grad (hf : ContDiff ℝ ∞ f) : rot (grad f) = 0 := by
  funext i x
  exact sub_eq_zero.mpr (congrFun (commute hf _ _) x)

theorem rot_rot (he : Regular E) (i : Fin 3) :
    rot (rot E) i = dir (axis i) (div E) - lap (E i) := by
  have d (j k : Fin 3) : dir (axis j) (rot E k) =
      dir (axis j) (dir (axis (k+1)) (E (k+2))) -
      dir (axis j) (dir (axis (k+2)) (E (k+1))) :=
    dir_sub (smooth_dir _ (he _)) (smooth_dir _ (he _)) _
  change dir (axis (i+1)) (rot E (i+2)) - dir (axis (i+2)) (rot E (i+1)) = _
  rw [d,d,dir_div he,lap,div,cycle _ i,div,cycle _ i]
  have h1 : i+1+1 = i+2 := by fin_cases i <;> rfl
  have h2 : i+1+2 = i := by fin_cases i <;> rfl
  have h3 : i+2+1 = i := by fin_cases i <;> rfl
  have h4 : i+2+2 = i+1 := by fin_cases i <;> rfl
  simp only [h1,h2,h3,h4,diff,grad]
  abel

theorem wave_eq (f : Scalar) : wave f = dir T (dir T f) - lap f := by
  rw [wave,lap,div,Fin.sum_univ_three]
  simp only [grad,x_axis,y_axis,z_axis]
  abel

end
end Theory.Electrodynamics
