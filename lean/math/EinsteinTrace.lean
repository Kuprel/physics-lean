import math.EinsteinGeometry

/-!
# Trace reversal and the exceptional dimensions

Work over the coordinate algebra. The inverse correction factor is
1/(n−2), not 1/2 in general dimension. The same computation gives the
kernel of taking the trace-free part, including the undetermined
multiple of the metric.
-/
namespace Theory.EinsteinGeometry.Patch
noncomputable section
open Matrix Curvature FirstOrderAction PalatiniVariation
variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}
variable (P : Patch n A)

def tr (T : Mat n A) := (P.inv * T).trace

theorem tr_ric : P.tr P.Ric = P.R :=
  (sum_inverse_eq_trace P.inv (inverse_symm _ _ P.symm P.right) P.Ric).symm

theorem tr_metric (b : A) : P.tr (b • P.g) = (n : ℝ) • b := by
  rw [tr,Matrix.mul_smul,inverse_left _ _ P.right,trace_smul,trace_one,Fintype.card_fin,
    smul_eq_mul,Nat.cast_smul_eq_nsmul,nsmul_eq_mul,mul_comm]

theorem tr_sub (S T : Mat n A) : P.tr (S-T) = P.tr S - P.tr T := by
  rw [tr,Matrix.mul_sub,trace_sub]
  rfl

theorem tr_scale (r : ℝ) (T : Mat n A) : P.tr (r • T) = r • P.tr T := by
  rw [tr,Matrix.mul_smul,trace_smul]
  rfl

/-- The same operation covers trace reversal and removal of the trace. -/
def correct (a : ℝ) (X : Mat n A) := X - (a • P.tr X) • P.g

theorem tr_correct (a : ℝ) (X : Mat n A) :
    P.tr (P.correct a X) = (1 - n * a) • P.tr X := by
  rw [correct,tr_sub,tr_metric,smul_smul,sub_smul,one_smul]

theorem correct_comp (a b : ℝ) (X : Mat n A) :
    P.correct a (P.correct b X) = P.correct (b + a * (1 - n * b)) X := by
  rw [correct,tr_correct,correct,correct,smul_smul,add_smul,add_smul,sub_sub]

theorem correct_zero (X : Mat n A) : P.correct 0 X = X := by
  simp [correct]

theorem trace_reversal (hn : n ≠ 2) :
    Function.LeftInverse (P.correct ((n : ℝ)-2)⁻¹) (P.correct (1/2)) ∧
    Function.RightInverse (P.correct ((n : ℝ)-2)⁻¹) (P.correct (1/2)) := by
  have ne : (n : ℝ)-2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  constructor <;> intro X <;> rw [correct_comp] <;>
    convert P.correct_zero X using 2 <;> field_simp <;> ring

theorem einstein_correction : P.G = P.correct (1/2) P.Ric := by
  rw [correct,tr_ric]
  rfl

theorem einstein_trace : P.tr P.G = (1 - (n : ℝ)/2) • P.R := by
  rw [einstein_correction,tr_correct,tr_ric,mul_one_div]

/-- Solve for the Ricci tensor in every dimension except two.
No division by the source coupling is used. -/
theorem trace_reversed (hn : n ≠ 2) (Λ κ : ℝ) (T : Mat n A) :
    P.Equation Λ κ T ↔ P.Ric = P.correct ((n : ℝ)-2)⁻¹ (κ • T - Λ • P.g) := by
  rw [Equation,← eq_sub_iff_add_eq,einstein_correction]
  obtain ⟨hl,hr⟩ := P.trace_reversal hn
  exact ⟨fun e => (hl _).symm.trans (congrArg _ e),
    fun e => (congrArg _ e).trans (hr _)⟩

theorem scalar_equation {Λ κ : ℝ} {T : Mat n A} (e : P.Equation Λ κ T) :
    (1 - (n : ℝ)/2) • P.R + (n : ℝ) • algebraMap ℝ A Λ = κ • P.tr T := by
  have h := congrArg P.tr ((eq_sub_iff_add_eq).mpr e)
  rw [einstein_trace,tr_sub,tr_scale,← IsScalarTower.algebraMap_smul A Λ P.g,tr_metric] at h
  exact eq_sub_iff_add_eq.mp h

/-- In dimension two the trace equation contains no scalar curvature. -/
theorem two_trace (Q : Patch 2 A) {Λ κ : ℝ} {T : Mat 2 A} (e : Q.Equation Λ κ T) :
    (2 : ℝ) • algebraMap ℝ A Λ = κ • Q.tr T := by
  have p := Q.scalar_equation e
  norm_num at p ⊢
  exact p

/-- In four dimensions trace reversal is an involution. -/
theorem four_involution (Q : Patch 4 A) (X : Mat 4 A) :
    Q.correct (1/2) (Q.correct (1/2) X) = X := by
  rw [correct_comp]
  norm_num
  exact Q.correct_zero X

def traceFree (T : Mat n A) := P.correct (n : ℝ)⁻¹ T

theorem traceFree_tr (hn : 0 < n) (T : Mat n A) : P.tr (P.traceFree T) = 0 := by
  rw [traceFree,tr_correct,mul_inv_cancel₀ (by positivity),sub_self,zero_smul]

theorem metric_injective (hn : 0 < n) : Function.Injective (fun b : A => b • P.g) := by
  intro a b e
  have h := congrArg P.tr e
  simp only [tr_metric] at h
  exact smul_right_injective A (show (n : ℝ) ≠ 0 by positivity) h

theorem traceFree_kernel (hn : 0 < n) (T : Mat n A) :
    P.traceFree T = 0 ↔ ∃! b : A, T = b • P.g := by
  rw [traceFree,correct,sub_eq_zero]
  refine ⟨fun e => ⟨_,e,fun b h => P.metric_injective hn (h.symm.trans e)⟩,?_⟩
  rintro ⟨b,rfl,_⟩
  rw [tr_metric,inv_smul_smul₀ (by positivity : (n : ℝ) ≠ 0)]

end
end Theory.EinsteinGeometry.Patch
