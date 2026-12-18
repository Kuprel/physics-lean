import math.AxialHeat
import math.AxialProduct

/-!
# From the Dirac heat equation to radial transport

This derives the equation used by the heat coefficient proof directly
from the untraced heat equation. The input is the regular part p of a
fundamental solution after removing the free Gaussian in radial gauge.
-/
namespace Theory.Axial
open QEDScattering (SpinMatrix Four)
open QEDLoop (unit contracted)
open Filter Set
open scoped Topology Matrix.Norms.Operator
noncomputable section

def amplitude (p : ℝ → Field) (t : ℝ) (x : Four) := (1 : SpinMatrix) + t • p t x
def full (p : ℝ → Field) (t : ℝ) (x : Four) := gaussian t x • amplitude p t x

variable {t q : ℝ} {A : Connection} {F : Four → Form} {p : ℝ → Field}

theorem angular (ht : 0 < t) (u : Field) (x : Four) (h : ∑ i, (x i:ℂ)*A i x = 0) :
    (∑ i, (2 * dx i (gaussian t) x) • cov A i u x) =
      (-gaussian t x / t) • fderiv ℝ u x x := by
  rw [← radial_cov A u x h,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gauss_dx ht,smul_smul]
  congr 1
  field_simp

theorem full_time (ht : 0 < t) {x : Four} (hp : ContDiff ℝ 1 (fun s => p s x)) :
    HasDerivAt (fun s => full p s x)
      ((∑ i, dx i (dx i (gaussian t)) x) • amplitude p t x +
        gaussian t x • (p t x + t • rate p t x)) t := by
  have hd := (hp.differentiable one_ne_zero t).hasDerivAt
  have hu := ((hasDerivAt_id' t).fun_smul hd).const_add (1:SpinMatrix)
  apply ((gauss_time ht x).fun_smul hu).congr_deriv
  rw [one_smul,add_comm]
  exact congrArg (fun z : SpinMatrix =>
    (∑ i, dx i (dx i (gaussian t)) x) • amplitude p t x + gaussian t x • z)
      (add_comm (t • rate p t x) (p t x))

theorem full_space (ht : 0 < t) (hA : ∀ i, Differentiable ℝ (A i))
    (hp : ContDiff ℝ 2 (p t)) (q : ℝ) (F : Four → Form)
    (x : Four) (hg : ∑ i, (x i:ℂ)*A i x = 0) :
    heatOp A q F (full p t) x =
      (∑ i, dx i (dx i (gaussian t)) x) • amplitude p t x +
        gaussian t x • (heatOp A q F (fun _ => 1) x + t • heatOp A q F (p t) x -
          fderiv ℝ (p t) x x) := by
  have hu : ContDiff ℝ 2 (amplitude p t) := contDiff_const.add (hp.const_smul t)
  have he : fderiv ℝ (amplitude p t) x x = t • fderiv ℝ (p t) x x := by
    have hd := (hp.differentiable (by norm_num) x).hasFDerivAt
    exact congrArg (fun L : Four →L[ℝ] SpinMatrix => L x)
      ((hd.const_smul t).const_add (1:SpinMatrix)).fderiv
  unfold full
  rw [heat_product hA q F (gauss_smooth t) hu,angular ht _ _ hg,he,smul_smul,
    div_mul_cancel₀ _ ht.ne']
  unfold amplitude
  rw [heat_affine hA q F hp]
  module

def Fundamental (A : Connection) (p : ℝ → Field) :=
  ∀ x, ∀ᶠ t in 𝓝[>] 0, HasDerivAt (fun s => full p s x)
    (contracted (fun i j => cov A i (cov A j (full p t)) x)) t

theorem normalize (hA : ∀ i, Differentiable ℝ (A i))
    (hF : ∀ x i j, curvature A x i j = -Complex.I * (q:ℂ) * F x i j)
    (hg : ∀ x, ∑ i, (x i:ℂ) * A i x = 0)
    (hs : ∀ t, ContDiff ℝ 2 (p t)) (ht : ∀ x, ContDiff ℝ 1 (fun t => p t x))
    (h : Fundamental A p) (x : Four) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), p t x + fderiv ℝ (p t) x x =
      heatOp A q F (fun _ => 1) x + t • (heatOp A q F (p t) x - rate p t x) := by
  filter_upwards [h x,self_mem_nhdsWithin] with t hd h₀
  have hpos : 0 < t := h₀
  have hu : ContDiff ℝ 2 (full p t) := by
    have ha : ContDiff ℝ 2 (amplitude p t) := contDiff_const.add ((hs t).const_smul t)
    exact (gauss_smooth t).fun_smul ha
  have he := (full_time hpos (ht x)).unique hd
  rw [square hA hu q F x (hF x),full_space hpos hA (hs t) q F x (hg x)] at he
  have hr := smul_right_injective SpinMatrix (gauss_pos hpos x).ne' (add_left_cancel he)
  rw [smul_sub,← add_sub_assoc,eq_sub_iff_add_eq,add_right_comm]
  exact eq_sub_iff_add_eq.mp hr

def ofSolution (hA : ∀ i, Differentiable ℝ (A i))
    (hF : ∀ x i j, curvature A x i j = -Complex.I * (q:ℂ) * F x i j)
    (hg : ∀ x, ∑ i, (x i:ℂ) * A i x = 0)
    (hs : ∀ t, ContDiff ℝ 2 (p t)) (ht : ∀ x, ContDiff ℝ 1 (fun t => p t x))
    (hx : ∀ x, ContinuousAt (fun t => fderiv ℝ (p t) x x) 0)
    (h₂ : ∀ x, ContinuousAt (fun t => heatOp A q F (p t) x) 0)
    (h : Fundamental A p) : Heat q F :=
  ⟨A,hA,hF,hg,p,hs,ht,hx,h₂,normalize hA hF hg hs ht h⟩

theorem full_diagonal (p : ℝ → Field) (t : ℝ) :
    full p t 0 = ((4*Real.pi*t)^2)⁻¹ • amplitude p t 0 := by
  simp [full,gaussian,lengthSq,one_div]

end
end Theory.Axial
