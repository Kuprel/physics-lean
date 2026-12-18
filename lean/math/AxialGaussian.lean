import math.AxialConnection

/-!
# The four-dimensional free heat kernel

We need its logarithmic space derivative as well as the heat equation.
No assertion about a small-time coefficient enters these computations.
-/
namespace Theory.Axial
open QEDScattering (Four)
open QEDLoop (unit)
open Real
noncomputable section

def lengthSq (x : Four) := ∑ i, x i ^ 2
def gaussian (t : ℝ) (x : Four) := exp (-lengthSq x / (4*t)) / (4*π*t)^2

theorem gauss_pos {t : ℝ} (ht : 0 < t) (x : Four) : 0 < gaussian t x := by
  unfold gaussian
  positivity

theorem shift (x : Four) (i : Index) (s : ℝ) :
    lengthSq (x + s • unit i) = lengthSq x + 2*x i*s + s^2 := by
  simp only [lengthSq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sq,
    Finset.sum_add_distrib]
  simp [unit,Pi.single_apply]

theorem gauss_smooth (t : ℝ) : ContDiff ℝ 2 (gaussian t) := by
  unfold gaussian lengthSq
  simp only [div_eq_mul_inv]
  fun_prop

theorem along_axis {f : Four → ℝ} {x : Four} (hf : DifferentiableAt ℝ f x) (i : Index) :
    HasDerivAt (fun s : ℝ => f (x + s • unit i)) (dx i f x) 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).smul_const (unit i)).const_add x
  rw [one_smul] at h
  apply hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 h
  simp

theorem gauss_dx {t : ℝ} (ht : 0 < t) (x : Four) (i : Index) :
    dx i (gaussian t) x = (-x i/(2*t)) * gaussian t x := by
  have h := along_axis ((gauss_smooth t).differentiable (by norm_num) x) i
  simp only [gaussian,shift] at h
  apply h.unique
  have ds := hasDerivAt_id' (0:ℝ)
  have dh := (((ds.const_mul (2*x i)).const_add (lengthSq x)).fun_add (ds.pow 2))
  apply ((dh.neg.div_const (4*t)).exp.div_const ((4*π*t)^2)).congr_deriv
  norm_num [gaussian]
  field_simp
  ring

theorem gauss_dxx {t : ℝ} (ht : 0 < t) (x : Four) (i : Index) :
    dx i (dx i (gaussian t)) x = (x i^2/(4*t^2) - 1/(2*t)) * gaussian t x := by
  have hx : DifferentiableAt ℝ (dx i (gaussian t)) x := by
    have h := ((gauss_smooth t).fderiv_right
      (show 1+1 ≤ (2:WithTop ℕ∞) by norm_num)).differentiable one_ne_zero x
    exact h.clm_apply (differentiableAt_const _)
  have h := along_axis hx i
  simp only [gauss_dx ht,Pi.add_apply,Pi.smul_apply,unit,Pi.single_eq_same,smul_eq_mul,
    mul_one] at h
  apply h.unique
  have dg := along_axis ((gauss_smooth t).differentiable (by norm_num) x) i
  apply ((((hasDerivAt_id' (0:ℝ)).const_add (x i)).neg.div_const (2*t)).fun_mul dg).congr_deriv
  rw [gauss_dx ht]
  simp only [Pi.neg_apply,zero_smul,add_zero]
  field_simp
  ring

theorem gauss_time {t : ℝ} (ht : 0 < t) (x : Four) :
    HasDerivAt (fun s => gaussian s x) (∑ i, dx i (dx i (gaussian t)) x) t := by
  have dt := hasDerivAt_id' t
  have hn := ((hasDerivAt_const t (-lengthSq x)).fun_div (dt.const_mul 4) (by positivity)).exp
  apply (hn.fun_div ((dt.const_mul (4*π)).pow 2) (by simp; positivity)).congr_deriv
  simp only [gauss_dxx ht,← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.sum_div,
    lengthSq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Pi.pow_apply,gaussian]
  push_cast
  field_simp
  ring

end
end Theory.Axial
