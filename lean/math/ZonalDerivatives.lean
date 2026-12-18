import math.TangentScore

/-!
# Mixed tangential derivatives of a zonal Gram identity

Differentiate on the unit sphere in each input separately. Only the
values on the sphere are compared, so the extensions of the features
away from the sphere need not be harmonic.
-/
namespace Theory.TangentScore
open GrothendieckThree Filter Topology
noncomputable section

def path (x : Dir) (u : Vec) (t : ℝ) := step x u (t/2)

@[simp] theorem path_zero (x : Dir) (u : Vec) : path x u 0 = x.val := by
  ext i
  simp [path,step,den]

theorem path_deriv (x : Dir) (u : Vec) : HasDerivAt (path x u) u 0 := by
  have h := (hasDerivAt_id' (0:ℝ)).div_const 2
  have h₂ := (h.pow 2).mul_const (sq u)
  have d := h₂.const_add 1
  have c := (h₂.const_sub 1).fun_div d (by norm_num)
  have e := (h.const_mul 2).fun_div d (by norm_num)
  refine hasDerivAt_pi.mpr fun i => ?_
  simpa [path,step,den] using! (c.mul_const (x.val i)).fun_add (e.mul_const (u i))

theorem left_dp (x : Dir) (u y : Vec) :
    HasDerivAt (fun t => dp (path x u t) y) (dp u y) 0 :=
  HasDerivAt.fun_sum fun i _ => ((hasDerivAt_pi.mp (path_deriv x u)) i).mul_const _

theorem right_dp (x : Vec) (y : Dir) (v : Vec) :
    HasDerivAt (fun t => dp x (path y v t)) (dp x v) 0 :=
  HasDerivAt.fun_sum fun i _ => ((hasDerivAt_pi.mp (path_deriv y v)) i).const_mul _

variable {ι : Type*} [Fintype ι] {p q r : ℝ → ℝ}
    {f : ι → Vec → ℝ} {D : ι → Vec → Vec →L[ℝ] ℝ}

structure Features (p : ℝ → ℝ) (f : ι → Vec → ℝ) (D : ι → Vec → Vec →L[ℝ] ℝ) : Prop where
  deriv : ∀ i (x : Dir), HasFDerivAt (f i) (D i x.val) x.val
  gram : ∀ x y : Dir, ∑ i, f i x.val * f i y.val = p (dp x.val y.val)

theorem Features.along (h : Features p f D) (i : ι) (x : Dir) (u : Vec) :
    HasDerivAt (fun t => f i (path x u t)) (D i x.val u) 0 := by
  have g : HasFDerivAt (f i) (D i x.val) (path x u 0) := by rw [path_zero]; exact h.deriv i x
  exact g.comp_hasDerivAt _ (path_deriv x u)

theorem Features.first (h : Features p f D) (hp : ∀ z, HasDerivAt p (q z) z)
    {x : Dir} {u : Vec} (hu : orth x u) (y : Dir) :
    ∑ i, D i x.val u * f i y.val = q (dp x.val y.val) * dp u y.val := by
  have d : HasDerivAt (fun t => ∑ i, f i (path x u t) * f i y.val)
      (∑ i, D i x.val u * f i y.val) 0 :=
    HasDerivAt.fun_sum fun i _ => (h.along i x u).mul_const _
  have e := (hp _).comp (0:ℝ) (left_dp x u y.val)
  rw [path_zero] at e
  exact d.unique (e.congr_of_eventuallyEq (.of_forall fun t => h.gram (ray x u hu (t/2)) y))

theorem Features.mixed (h : Features p f D) (hp : ∀ z, HasDerivAt p (q z) z)
    (hq : ∀ z, HasDerivAt q (r z) z) {x y : Dir} {u v : Vec}
    (hu : orth x u) (hv : orth y v) :
    ∑ i, D i x.val u * D i y.val v =
      r (dp x.val y.val) * dp x.val v * dp u y.val + q (dp x.val y.val) * dp u v := by
  have d : HasDerivAt (fun t => ∑ i, D i x.val u * f i (path y v t))
      (∑ i, D i x.val u * D i y.val v) 0 :=
    HasDerivAt.fun_sum fun i _ => (h.along i y v).const_mul _
  have e := ((hq _).comp (0:ℝ) (right_dp x.val y v)).fun_mul (right_dp u y v)
  simp only [Function.comp_apply,path_zero] at e
  exact d.unique (e.congr_of_eventuallyEq (.of_forall fun t => h.first hp hu (ray y v hv (t/2))))
end
end Theory.TangentScore
