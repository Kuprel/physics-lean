import math.SchrodingerTime
import math.Uncertainty

/-!
# Two pictures of evolution and rates of expectation values

The operator calculation is in a C*-algebra. The scalar calculation
requires a solution only at the time being differentiated.
-/
namespace Theory.SchrodingerMath
noncomputable section
open Complex
open scoped InnerProductSpace

section Algebra
variable {A : Type*} [CStarAlgebra A]
variable {H : ℝ → A} {V : ℝ → ℝ → A}

/-- The observable itself may also be changing. -/
theorem heisenberg (e : Evolves H V) (a : ℝ) {t : ℝ} (hh : IsSelfAdjoint (H t))
    {X : ℝ → A} {X' : A} (dx : HasDerivAt X X' t) :
    HasDerivAt (fun s => star (V a s) * X s * V a s)
      (star (V a t) * (X' + I • (H t * X t - X t * H t)) * V a t) t := by
  have d := e.2 a t
  refine ((d.star.mul dx).mul d).congr_deriv ?_
  simp only [Pi.mul_apply,star_smul,star_mul,star_neg,Complex.star_def,conj_I,
    neg_neg,hh.star_eq,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_sub,
    mul_sub,sub_mul,mul_assoc,neg_smul,mul_neg]
  abel

/-- Commutator evolution is equivalent to unitary conjugation, also for
a continuous family of noncommuting operators. -/
theorem time_von_neumann [Nontrivial A] (hc : Continuous H)
    (hh : ∀ t, IsSelfAdjoint (H t)) (a : ℝ) (X : A) (Y : ℝ → A) :
    let W := Dyson.U (Dyson.generator H) a
    (Y a = X ∧ ∀ t, HasDerivAt Y (-I • (H t * Y t - Y t * H t)) t) ↔
      ∀ t, Y t = W t * X * star (W t) := by
  let W := Dyson.U (Dyson.generator H) a
  have e : Evolves H (Dyson.U (Dyson.generator H)) := (ordered_series hc hh).mpr rfl
  have hw (t : ℝ) : W t * star (W t) = 1 :=
    (Unitary.mem_iff.mp ((ordered_cocycle hc hh).unitary a t)).2
  constructor
  · rintro ⟨z,d⟩ t
    have hz (s : ℝ) : HasDerivAt (fun u => star (W u) * Y u * W u) 0 s := by
      simpa only [neg_smul,neg_add_cancel,mul_zero,zero_mul] using heisenberg e a (hh s) (d s)
    have he := is_const_of_deriv_eq_zero (fun u => (hz u).differentiableAt)
      (fun u => (hz u).deriv) t a
    have wa : W a = 1 := e.1 a
    rw [wa,z,star_one,one_mul,mul_one] at he
    change Y t = W t * X * star (W t)
    rw [← he,← mul_assoc,← mul_assoc,hw,one_mul,mul_assoc,hw,mul_one]
  · intro h
    have hy : Y = fun t => W t * X * star (W t) := funext h
    refine ⟨by rw [h,e.1,star_one,one_mul,mul_one],?_⟩
    intro t
    rw [hy]
    have d : HasDerivAt W (-I • (H t * W t)) t := e.2 a t
    refine ((d.mul_const X).mul d.star).congr_deriv ?_
    simp only [star_smul,star_mul,star_neg,Complex.star_def,conj_I,neg_neg,(hh t).star_eq,
      smul_mul_assoc,mul_smul_comm,smul_sub,mul_assoc,neg_smul,neg_mul]
    abel

end Algebra

section Vectors
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E
variable {ψ : ℝ → E} {t : ℝ} {H : E →L[ℂ] E}

/-- Ehrenfest's identity for a fixed observable. The Hamiltonian is
needed only at the instant `t`. -/
theorem ehrenfest (hh : IsSelfAdjoint H) (X : Op)
    (d : HasDerivAt ψ (-I • H (ψ t)) t) :
    HasDerivAt (fun s => ⟪ψ s,X (ψ s)⟫_ℂ)
      (I * ⟪ψ t,H (X (ψ t)) - X (H (ψ t))⟫_ℂ) t := by
  have db : HasDerivAt (fun s => X (ψ s)) (-I • X (H (ψ t))) t := by
    rw [← map_smul]
    exact (X.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t d
  refine (d.inner ℂ db).congr_deriv ?_
  have sym : ⟪H (ψ t),X (ψ t)⟫_ℂ = ⟪ψ t,H (X (ψ t))⟫_ℂ := hh.isSymmetric _ _
  rw [inner_smul_right,inner_smul_left,sym,inner_sub_right,map_neg,conj_I]
  ring

theorem conserved (X : Op) {K : ℝ → Op} (hh : ∀ s, IsSelfAdjoint (K s))
    (d : ∀ s, HasDerivAt ψ (-I • K s (ψ s)) s)
    (hc : ∀ s, K s * X = X * K s) (a b : ℝ) :
    ⟪ψ a,X (ψ a)⟫_ℂ = ⟪ψ b,X (ψ b)⟫_ℂ := by
  have dz (s : ℝ) : HasDerivAt (fun u => ⟪ψ u,X (ψ u)⟫_ℂ) 0 s := by
    have h : K s (X (ψ s)) = X (K s (ψ s)) := DFunLike.congr_fun (hc s) _
    simpa only [h,sub_self,inner_zero_right,mul_zero] using ehrenfest (hh s) X (d s)
  exact is_const_of_deriv_eq_zero (fun u => (dz u).differentiableAt) (fun u => (dz u).deriv) a b

open Uncertainty

/-- Robertson's inequality controls the instantaneous speed of any
self-adjoint observable. No division by a possibly zero spread is needed. -/
theorem expectation_speed (hh : IsSelfAdjoint H) {X : E →L[ℂ] E} (hx : IsSelfAdjoint X)
    (d : HasDerivAt ψ (-I • H (ψ t)) t) :
    |deriv (fun s => mean X.toLinearMap (ψ s)) t| ≤
      2 * spread H.toLinearMap (ψ t) * spread X.toLinearMap (ψ t) := by
  let z := ⟪ψ t,H (X (ψ t)) - X (H (ψ t))⟫_ℂ
  have de : HasDerivAt (fun s => mean X.toLinearMap (ψ s)) (I*z).re t :=
    reCLM.hasFDerivAt.comp_hasDerivAt t (ehrenfest hh X d)
  have h : ‖z‖ / 2 ≤ spread H.toLinearMap (ψ t) * spread X.toLinearMap (ψ t) :=
    robertson _ _ hh.isSymmetric hx.isSymmetric _
  rw [de.deriv]
  apply (abs_re_le_norm _).trans
  rw [norm_mul,norm_I,one_mul]
  linarith

end Vectors
end
end Theory.SchrodingerMath
