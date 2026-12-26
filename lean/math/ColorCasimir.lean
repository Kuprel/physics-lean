import Mathlib
import math.Irreducible

/-!
# Fundamental and adjoint Casimirs of SU(N)

The generators are a full traceless family in the physicists' trace
normalization. Adjoining the identity gives a square matrix of coordinates
whose trace-dual is its inverse. Reversing the inverse relation gives the
completeness identity and fixes both Casimirs and the quark pair spectrum.
-/
namespace Theory.ColorCasimir
open Matrix
open scoped Kronecker
noncomputable section
abbrev Color (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Labels (n : ℕ) := Fin (n^2-1)
variable {n : ℕ} {T : Labels n → Color n}

structure Normalized (T : Labels n → Color n) : Prop where
  size : 2 ≤ n
  traceless : ∀ a, (T a).trace = 0
  norm : ∀ a b, (T a * T b).trace = if a = b then 1/2 else 0

private def column (T : Labels n → Color n) : Option (Labels n) → Color n
  | none => 1
  | some a => T a

private def dual (T : Labels n → Color n) : Option (Labels n) → Color n
  | none => (n:ℂ)⁻¹ • (1:Color n)
  | some a => (2:ℂ) • T a

theorem completeness (h : Normalized T) (i j k l : Fin n) :
    (∑ a, T a i j * T a k l) =
      ((1:Color n) i l * (1:Color n) k j -
       (1:Color n) i j * (1:Color n) k l / n) / 2 := by
  let A := Matrix.of fun a (p : Fin n × Fin n) => dual T a p.2 p.1
  let B := Matrix.of fun (p : Fin n × Fin n) a => column T a p.1 p.2
  have hn := h.size
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have card : Fintype.card (Option (Labels n)) = Fintype.card (Fin n × Fin n) := by
    simp only [Fintype.card_option,Labels,Fintype.card_fin,Fintype.card_prod,sq]
    have : 1 ≤ n*n := by nlinarith
    omega
  have left : A * B = 1 := by
    ext a b
    have eq : (A * B) a b = (column T b * dual T a).trace := by
      simp only [A,B,Matrix.mul_apply,Fintype.sum_prod_type,of_apply,trace,diag_apply]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [eq]
    cases a <;> cases b <;>
      simp [column,dual,Matrix.one_apply,trace_smul,trace_one,
        h.norm,h.traceless,nz,eq_comm]
  have right := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ card).mp left
  have e := congrArg (fun M => M (i,j) (l,k)) right
  simp only [A,B,Matrix.mul_apply,of_apply,Fintype.sum_option,column,dual,Matrix.smul_apply,
    smul_eq_mul,Matrix.one_apply,Prod.mk.injEq] at e
  have t : (∑ a, T a i j * (2 * T a k l)) = 2 * ∑ a, T a i j * T a k l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [t] at e
  simp only [Matrix.one_apply]
  rw [show (if k = j then (1:ℂ) else 0) = (if j = k then 1 else 0) by simp [eq_comm]]
  rw [show (if i = l ∧ j = k then (1:ℂ) else 0) =
    (if i = l then 1 else 0) * (if j = k then 1 else 0) by split_ifs <;> simp_all] at e
  linear_combination e/2

theorem sandwich (h : Normalized T) (X : Color n) :
    ∑ a, T a * X * T a =
      (X.trace / 2) • (1:Color n) - (1/(2*n):ℂ) • X := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.mul_apply,Finset.sum_mul,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext k
    rw [Finset.sum_comm]
  have step (k l : Fin n) : ∑ a, T a i l * X l k * T a k j =
      (1:Color n) i j * ((1:Color n) k l * X l k) / 2 -
      (1:Color n) k j * ((1:Color n) i l * X l k) / (2*n) := by
    simp_rw [mul_right_comm (T _ i l) (X l k),← Finset.sum_mul]
    rw [completeness h]
    ring
  simp_rw [step,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum]
  simp [Matrix.one_apply,ite_mul,trace,eq_comm]
  split_ifs <;> ring

theorem fundamental (h : Normalized T) :
    ∑ a, T a * T a = (((n:ℂ)^2-1)/(2*n)) • (1:Color n) := by
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := h.size; omega)
  simpa only [mul_one,trace_one,Fintype.card_fin,← sub_smul,
    show (n:ℂ)/2-1/(2*n) = ((n:ℂ)^2-1)/(2*n) by field_simp] using sandwich h 1

def ad (T X : Color n) := T * X - X * T

theorem adjoint (h : Normalized T) (X : Color n) (hx : X.trace = 0) :
    ∑ a, ad (T a) (ad (T a) X) = (n:ℂ) • X := by
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := h.size; omega)
  have step (a : Labels n) : ad (T a) (ad (T a) X) =
      (T a * T a) * X + X * (T a * T a) - (2:ℂ) • (T a * X * T a) := by
    unfold ad
    rw [show (2:ℂ) = 1 + 1 by norm_num,add_smul,one_smul]
    noncomm_ring
  simp_rw [step,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Matrix.sum_mul,
    ← Matrix.mul_sum,← Finset.smul_sum,fundamental h,sandwich h,hx]
  simp only [Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,zero_div,zero_smul,zero_sub,
    smul_neg,smul_smul,sub_neg_eq_add,← add_smul]
  congr 1
  field_simp
  ring

/-- Row and column indices are respectively the quark and antiquark labels. -/
def pair (T : Labels n → Color n) :=
  ∑ a, T a ⊗ₖ (-(T a)ᵀ)

def amplitudes (X : Color n) := Xᵀ.vec

theorem pair_action (h : Normalized T) (X : Color n) :
    pair T *ᵥ amplitudes X =
      amplitudes ((1/(2*n):ℂ) • X - (X.trace/2) • (1:Color n)) := by
  have step (a : Labels n) : (T a ⊗ₖ (-(T a)ᵀ)) *ᵥ amplitudes X =
      amplitudes (-(T a * X * T a)) := by
    rw [amplitudes,kronecker_mulVec_vec,amplitudes,transpose_neg,transpose_mul,transpose_mul,
      neg_mul,neg_mul,Matrix.mul_assoc]
  rw [pair,sum_mulVec]
  simp_rw [step]
  rw [← neg_sub,sandwich h X |>.symm,← Finset.sum_neg_distrib]
  funext p
  simp only [Finset.sum_apply,amplitudes,Matrix.vec,transpose_apply,Matrix.sum_apply]

/-- The line of scalar matrices carries the singlet representation. -/
theorem singlet {T : Labels 3 → Color 3} (h : Normalized T) (z : ℂ) :
    pair T *ᵥ amplitudes (z • (1:Color 3)) = (-4/3:ℂ) • amplitudes (z • (1:Color 3)) := by
  rw [pair_action h, trace_smul,trace_one,Fintype.card_fin,smul_smul,← sub_smul]
  funext p
  simp only [amplitudes,Matrix.vec,transpose_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
  push_cast
  ring

/-- The traceless matrices carry the octet. -/
theorem octet {T : Labels 3 → Color 3} (h : Normalized T) (X : Color 3) (hx : X.trace = 0) :
    pair T *ᵥ amplitudes X = (1/6:ℂ) • amplitudes X := by
  rw [pair_action h,hx,zero_div,zero_smul,sub_zero]
  funext p
  norm_num [amplitudes,Matrix.vec]

theorem eight :
    Module.finrank ℂ (LinearMap.ker (traceLinearMap (Fin 3) ℂ ℂ)) = 8 := by
  let f := traceLinearMap (Fin 3) ℂ ℂ
  have sur : Function.Surjective f := by
    intro z
    exact ⟨single 0 0 z,by simp [f]⟩
  have e := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_self,Module.finrank_matrix,
    Module.finrank_self,Fintype.card_fin] at e
  change Module.finrank ℂ f.ker = 8
  omega

theorem decompose (X : Color 3) :
    ∃ (z : ℂ) (Y : Color 3), Y.trace = 0 ∧ X = z • (1:Color 3) + Y := by
  refine ⟨X.trace/3, X - (X.trace/3) • (1:Color 3),?_,by abel⟩
  rw [trace_sub,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul]
  push_cast
  ring

end
end Theory.ColorCasimir
