import FromAxioms.HallCell
import FromAxioms.HallResponse

/-!
# The curvature in a local frame

A frame need not be unitary. Using its actual inverse gives the
determinant connection tr(E W⁻¹ dW). Its exterior derivative is the
occupied-projector curvature, independently of the chosen frame.
-/
namespace FromAxioms.Hall
noncomputable section
open Set Filter Topology Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate ContDiff Real
open Adiabatic
variable {n : ℕ}

theorem third {E : M n} (he : E*E = E) (X : M n) :
    bracket E (bracket E (bracket X E)) = bracket X E := by
  apply off_twice he
  rw [D_apply,bracket,mul_sub,sub_mul,← mul_assoc,← mul_assoc E E X,he,mul_assoc X E E,he]
  abel

theorem projected {E : M n} (he : E*E = E) (X Y : M n) :
    trace (E * bracket (bracket X E) (bracket Y E)) = -trace (E * bracket X Y) := by
  rw [← cyclic,← cyclic _ Y E,trace_mul_comm _ E,← cyclic,third he]
  rw [← cyclic]
  have hx : bracket X E = -bracket E X := by unfold bracket; abel
  rw [hx,neg_mul,trace_neg]

theorem trace_conj {U V : M n} (hu : U*V = 1) (A : M n) :
    trace (V*A*U) = trace A := by rw [trace_mul_cycle,hu,one_mul]

theorem conjugate_product {U V : M n} (hu : U*V = 1) (A B : M n) :
    V * (A*B) * U = V*A*U * (V*B*U) := by
  rw [← mul_assoc,← mul_assoc,← mul_assoc,Matrix.mul_assoc (V*A) U V,hu,mul_one]

theorem conjugate_bracket {U V : M n} (hu : U*V = 1) (A B : M n) :
    V * bracket A B * U = bracket (V*A*U) (V*B*U) := by
  rw [bracket,mul_sub,sub_mul,conjugate_product hu,conjugate_product hu,bracket]

namespace Frame
variable {Q : Point → M n} (F : Frame Q)

def B (v p : Point) := F.V p * d F.W v p
def form (v p : Point) := trace (F.E * F.B v p)

theorem reduced (p : Point) : F.V p * Q p * F.W p = F.E := by
  rw [mul_assoc,F.intertwines,← mul_assoc,F.left,one_mul]

theorem dinv (p v : Point) : d F.V v p = -F.B v p * F.V p := by
  have hv := line_rate (F.invReg.differentiable (by decide)) v p
  have hw := line_rate (F.reg.differentiable (by decide)) v p
  have he := (hv.mul hw).unique ((hasDerivAt_const (0:ℝ) (1:M n)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => F.left (p+t • v)))
  simp only [zero_smul,add_zero] at he
  have ha := congrArg (fun Z => Z * F.V p) he
  simp only [add_mul,Matrix.mul_assoc,F.right,mul_one,zero_mul] at ha
  rw [B,neg_mul,Matrix.mul_assoc]
  exact eq_neg_of_add_eq_zero_left ha

theorem dproj (hq : ContDiff ℝ 2 Q) (v p : Point) :
    F.V p * d Q v p * F.W p = bracket (F.B v p) F.E := by
  have hw := line_rate (F.reg.differentiable (by decide)) v p
  have hq' := line_rate (hq.differentiable (by decide)) v p
  have he := (hq'.mul hw).unique ((hw.mul_const F.E).congr_of_eventuallyEq
    (Eventually.of_forall fun t => F.intertwines (p+t • v)))
  simp only [zero_smul,add_zero] at he
  rw [Matrix.mul_assoc,eq_sub_of_add_eq he,mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc]
  have ha : F.V p * Q p = F.E * F.V p := by
    rw [← F.reduced p,Matrix.mul_assoc _ (F.W p),F.right,mul_one]
  rw [ha,Matrix.mul_assoc F.E]
  rfl
end Frame


theorem d_reg {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {W : Point → A} (h : ContDiff ℝ 2 W) (v : Point) : ContDiff ℝ 1 (d W v) :=
  (h.fderiv_right (by decide)).clm_apply contDiff_const

theorem mixed {W : Point → M n} (h : ContDiff ℝ 2 W) (u v p : Point) :
    d (d W v) u p = d (d W u) v p := by
  have he : ContDiff ℝ 1 (fderiv ℝ W) := h.fderiv_right (by decide)
  have hf := he.differentiable one_ne_zero p
  unfold d
  simp only [fderiv_clm_apply hf (differentiableAt_const _),fderiv_fun_const,
    Pi.zero_apply,ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply]
  exact (h.contDiffAt.isSymmSndFDerivAt (by simp)).eq u v

namespace Frame
variable {Q : Point → M n} (F : Frame Q)

theorem form_reg (v : Point) : ContDiff ℝ 1 (F.form v) :=
  (trCL n).contDiff.comp ((contDiff_const (c := F.E)).mul
    ((F.invReg.of_le (by decide : (1:ℕ∞ω) ≤ 2)).mul (d_reg F.reg v)))

theorem form_rate (v u p : Point) :
    d (F.form v) u p =
      -trace (F.E * (F.B u p * F.B v p)) + trace (F.E * (F.V p * d (d F.W v) u p)) := by
  have hh := (line_rate (F.invReg.differentiable (by decide)) u p).mul
    (line_rate ((d_reg F.reg v).differentiable one_ne_zero) u p)
  have ht := (trCL n).hasFDerivAt.comp_hasDerivAt 0 (hh.const_mul F.E)
  have he := (line_rate ((F.form_reg v).differentiable one_ne_zero) u p).unique ht
  rw [he,tr_apply,zero_smul,add_zero,F.dinv,Matrix.mul_assoc,neg_mul,
    mul_add,mul_neg,trace_add,trace_neg]
  rfl

theorem curl (hq : ContDiff ℝ 2 Q) (p : Point) :
    curvature Q p = d (F.form ey) ex p - d (F.form ex) ey p := by
  rw [curvature,← trace_conj (F.right p),conjugate_product (F.right p),
    conjugate_bracket (F.right p),F.reduced,F.dproj hq,F.dproj hq,projected F.idem,
    F.form_rate,F.form_rate,mixed F.reg ex ey,bracket,mul_sub,trace_sub]
  abel
end Frame


end
end FromAxioms.Hall
