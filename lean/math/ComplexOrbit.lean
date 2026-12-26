import Mathlib
import math.Irreducible

/-!
# Adjoining the vacuum and complexifying a real excitation space

The three coordinates are the vacuum amplitude and the real and
imaginary parts of a centered vector. Real symmetric operators act
on both parts of the excitation and fix the vacuum.
-/
namespace Theory.ComplexOrbit
open Complex
open scoped InnerProductSpace ComplexConjugate
noncomputable section

def Space (E : Type) := ℂ × E × E

variable {E : Type}

def pack (a : ℂ) (x y : E) : Space E := (a,x,y)
def vac (x : Space E) : ℂ := x.1
def R (x : Space E) : E := x.2.1
def J (x : Space E) : E := x.2.2

@[ext] theorem ext {x y : Space E} (a : vac x = vac y) (b : R x = R y)
    (c : J x = J y) : x = y := Prod.ext a (Prod.ext b c)

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

instance group : AddCommGroup (Space E) := inferInstanceAs (AddCommGroup (ℂ × E × E))

instance action : SMul ℂ (Space E) :=
  ⟨fun a x => pack (a*vac x) (a.re • R x - a.im • J x) (a.im • R x + a.re • J x)⟩

section
omit [InnerProductSpace ℝ E]
@[simp] theorem vac_add (x y : Space E) : vac (x+y) = vac x + vac y := rfl
@[simp] theorem R_add (x y : Space E) : R (x+y) = R x + R y := rfl
@[simp] theorem J_add (x y : Space E) : J (x+y) = J x + J y := rfl
@[simp] theorem vac_zero : vac (0 : Space E) = 0 := rfl
@[simp] theorem R_zero : R (0 : Space E) = 0 := rfl
@[simp] theorem J_zero : J (0 : Space E) = 0 := rfl
end
@[simp] theorem vac_smul (a : ℂ) (x : Space E) : vac (a • x) = a*vac x := rfl
@[simp] theorem R_smul (a : ℂ) (x : Space E) :
    R (a • x) = a.re • R x - a.im • J x := rfl
@[simp] theorem J_smul (a : ℂ) (x : Space E) :
    J (a • x) = a.im • R x + a.re • J x := rfl

instance mod : Module ℂ (Space E) where
  one_smul x := by apply ext <;> simp
  mul_smul a b x := by
    apply ext
    · simp [mul_assoc]
    · simp only [R_smul,J_smul,mul_re,mul_im]; module
    · simp only [R_smul,J_smul,mul_re,mul_im]; module
  smul_zero a := by apply ext <;> simp
  smul_add a x y := by apply ext <;> simp [mul_add,smul_add] <;> abel
  add_smul a b x := by apply ext <;> simp [add_mul,add_smul] <;> abel
  zero_smul x := by apply ext <;> simp

def form (x y : Space E) : ℂ :=
  conj (vac x)*vac y + (⟪R x,R y⟫_ℝ + ⟪J x,J y⟫_ℝ : ℝ) +
    (⟪R x,J y⟫_ℝ - ⟪J x,R y⟫_ℝ : ℝ)*I

theorem diagonal (x : Space E) : (form x x).re =
    ‖vac x‖^2 + (‖R x‖^2 + ‖J x‖^2) := by
  rw [form,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,mul_comm (conj _) _,Complex.mul_conj,
    ← Complex.sq_norm]
  simp only [add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]

@[instance_reducible] def core (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    InnerProductSpace.Core ℂ (Space E) where
  inner := form
  conj_inner_symm x y := by
    simp only [form,map_add,map_mul,conj_conj,conj_ofReal,conj_I]
    rw [real_inner_comm (R x) (R y),real_inner_comm (J x) (J y),
      real_inner_comm (J x) (R y),real_inner_comm (R x) (J y)]
    push_cast
    ring
  re_inner_nonneg x := by
    change 0 ≤ (form x x).re
    rw [diagonal]
    positivity
  add_left x y z := by
    simp only [form,vac_add,R_add,J_add,map_add,inner_add_left]
    push_cast
    ring
  smul_left x y a := by
    change form (a • x) y = conj a * form x y
    simp only [form,vac_smul,R_smul,J_smul,map_mul,inner_add_left,inner_sub_left,
      real_inner_smul_left]
    push_cast
    apply Complex.ext <;> simp <;> ring
  definite x hx := by
    have h := congrArg Complex.re hx
    rw [diagonal,zero_re] at h
    have a := sq_nonneg ‖vac x‖
    have b := sq_nonneg ‖R x‖
    have c := sq_nonneg ‖J x‖
    apply ext <;> simp only [vac_zero,R_zero,J_zero] <;>
      apply norm_eq_zero.mp <;> nlinarith only [a,b,c,h]

instance normed : NormedAddCommGroup (Space E) :=
  letI : InnerProductSpace.Core ℂ (Space E) := core E
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

instance hilbert : InnerProductSpace ℂ (Space E) :=
  letI : InnerProductSpace.Core ℂ (Space E) := core E
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (Space E))

theorem sqnorm (x : Space E) : ‖x‖^2 = ‖vac x‖^2 + (‖R x‖^2 + ‖J x‖^2) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact diagonal x

abbrev Parts (E : Type) := WithLp 2 (ℂ × WithLp 2 (E × E))

def coordinates : Space E ≃ᵢ Parts E where
  toFun x := WithLp.toLp 2 (vac x,WithLp.toLp 2 (R x,J x))
  invFun x := pack x.fst x.snd.fst x.snd.snd
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2,sqnorm]
    rfl

instance complete [CompleteSpace E] : CompleteSpace (Space E) :=
  (coordinates (E := E)).completeSpace

theorem path {X : Type} [TopologicalSpace X] {a : X → ℂ} {x y : X → E}
    (p : Continuous a) (q : Continuous x) (r : Continuous y) :
    Continuous (fun t => pack (a t) (x t) (y t)) := by
  have h := (WithLp.prod_continuous_toLp 2 E E).comp (q.prodMk r)
  exact coordinates.symm.continuous.comp
    ((WithLp.prod_continuous_toLp 2 ℂ _).comp (p.prodMk h))

def Ω (E : Type) [Zero E] : Space E := pack 1 0 0

theorem vacuum (x : Space E) : ⟪Ω E,x⟫_ℂ = vac x := by
  change form _ _ = _
  simp [form,Ω,vac,pack,J,R]

theorem unit (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ‖Ω E‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),vacuum]
  simp [Ω,pack,vac]

theorem excited [Nontrivial E] : ∃ x : Space E, x ≠ 0 ∧ ⟪Ω E,x⟫_ℂ = 0 := by
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  exact ⟨pack 0 x 0,fun h => hx (congrArg R h),vacuum _⟩

def lift (T : E →L[ℝ] E) (h : ∀ x, ‖T x‖ ≤ ‖x‖) : Space E →L[ℂ] Space E :=
  let L : Space E →ₗ[ℂ] Space E :=
    { toFun := fun x => pack (vac x) (T (R x)) (T (J x))
      map_add' := by
        intro x y
        apply ext
        · rfl
        · exact map_add T _ _
        · exact map_add T _ _
      map_smul' := by
        intro a x
        apply ext
        · rfl
        · change T (a.re • R x - a.im • J x) = a.re • T (R x) - a.im • T (J x)
          rw [map_sub,map_smul,map_smul]
        · change T (a.im • R x + a.re • J x) = a.im • T (R x) + a.re • T (J x)
          rw [map_add,map_smul,map_smul] }
  L.mkContinuous 1 (by
    intro x
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sqnorm,sqnorm]
    exact add_le_add le_rfl (add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) (h (R x)) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (h (J x)) 2)))

theorem symmetry {T : E →L[ℝ] E} {h : ∀ x, ‖T x‖ ≤ ‖x‖}
    (u : ∀ x y, ⟪T x,y⟫_ℝ = ⟪x,T y⟫_ℝ) (x y : Space E) :
    ⟪lift T h x,y⟫_ℂ = ⟪x,lift T h y⟫_ℂ := by
  change form (pack (vac x) (T (R x)) (T (J x))) y =
    form x (pack (vac y) (T (R y)) (T (J y)))
  simp only [form,vac,pack,R,J,u]

theorem decay {T : E →L[ℝ] E} {h : ∀ x, ‖T x‖ ≤ ‖x‖}
    {c : ℝ} (hc : 0 ≤ c) (b : ∀ x, ‖T x‖ ≤ c*‖x‖) (x : Space E)
    (hx : ⟪Ω E,x⟫_ℂ = 0) : ‖lift T h x‖ ≤ c*‖x‖ := by
  rw [vacuum] at hx
  apply le_of_sq_le_sq _ (by positivity)
  rw [sqnorm,mul_pow,sqnorm]
  change ‖vac x‖^2+(‖T (R x)‖^2+‖T (J x)‖^2) ≤ _
  simp only [hx,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,mul_add,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (b _) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (b _) 2)

end
end Theory.ComplexOrbit
