import math.ConicalCharges

/-!
# Solving for the radial profile

Every smooth radial lapse has the auxiliary derivative data required
by the curvature calculation. The family solving the equations has a
quadratic term, a constant term and an inverse square term.
-/
namespace Theory.ThermalSphere
set_option autoImplicit false
open Curvature
variable {A : Type*} [CommRing A] [Algebra ℝ A]
variable {δ : Fin 4 → Derivation ℝ A A} {r u C D s c t k m e P f : A}

def profile (k m e r u : A) := k*r^2 - m + (e*u)^2

theorem adapted (h : Schwarzschild.Chart 0 r u s c t δ) (hc : Commuting δ)
    (hC : constant δ C) (hf : isRadial δ f) :
    ∃ a b Z, 2*b = u ∧ Chart δ r f a b C s c t Z := by
  let b := (1/2:ℝ) • u
  have eb : 2*b = u := by rw [two_mul]; unfold b; rw [←add_smul]; norm_num
  have db (i) : δ i b = if i = 1 then -(2*b^2) else 0 := by
    apply two_cancel
    rw [show 2*δ i b = δ i (2*b) by
      rw [Derivation.leibniz,Schwarzschild.deriv_two,smul_eq_mul,smul_zero,add_zero],
      eb,h.reciprocal,← eb]
    split_ifs <;> ring
  let a := (1/2:ℝ) • (δ 1 f) + b*f
  have ea : 2*(a-b*f) = δ 1 f := by
    unfold a
    rw [add_sub_cancel_right,two_mul,← add_smul]
    norm_num
  refine ⟨a,b,δ 1 a+2*b*a,eb,⟨by rw [eb,h.radius_unit],h.sine_unit,h.radius,?_,?_,
    db,hC,h.sine,h.cosine,h.cosecant⟩⟩
  · intro i
    split_ifs with e
    · rw [e,ea]
    exact hf i e
  intro i
  split_ifs with e
  · rw [e,add_sub_cancel_right]
  simp [a,Derivation.leibniz,hc i 1 f,hf i e,db,e]

theorem solve (h : Schwarzschild.Chart 0 r u s c t δ) (hc : Commuting δ)
    (hC : constant δ C) (hk : constant δ k) (hm : constant δ m) (he : constant δ e)
    (hp : constant δ P) (hd : C*(4*k) = 1) (mag : P^2 = 3*C) :
    let F := profile k m e r u
    Equations δ (metric r F C s) (inverse u F (4*k) t) r u
      (field (-(2*e*u^3)) 0) (field 0 (P*s)) := by
  intro F
  have hu := h.radius_unit
  have df (i) : δ i F = if i = 1 then 2*(k*r-e^2*u^3) else 0 := by
    simp [F,profile,Derivation.leibniz,Derivation.leibniz_pow,h.radius,h.reciprocal,
      hk i,hm i,he i]
    split_ifs <;> ring
  obtain ⟨a,b,Z,eb,A1⟩ := adapted h hc hC
    (show isRadial δ F from fun i hi => by rw [df,ite_eq_right hi])
  have da : a-b*F = k*r-e^2*u^3 := by
    apply two_cancel
    have z := A1.df 1
    rw [df,ite_eq_left rfl,ite_eq_left rfl] at z
    exact z.symm
  have force : 4*((2*b)*(a-b*F)) = 4*k - 4*e^2*(2*b)^4 := by
    rw [da,eb]
    linear_combination 4*k * hu
  have dz : 4*Z = 4*e^2*(2*b)^4 + 3*(4*k) := by
    have g := congrArg (δ 1) da
    simp [Derivation.leibniz,Derivation.leibniz_pow,hk 1,
      he 1,h.radius,h.reciprocal,A1.da,A1.db,A1.df] at g
    rw [da,← eb] at g
    rw [← eb] at da
    linear_combination 4 * g + 8 * b * da + 8 * k * A1.radial
  have eq := A1.solution hd hc he hp mag dz force
  rw [eb] at eq
  exact eq

end Theory.ThermalSphere
