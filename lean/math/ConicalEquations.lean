import math.ConicalSources
import math.ConicalFlux

/-!
# Einstein, scalar and gauge equations in four spacetime dimensions

All equations use the same metric and its Levi-Civita connection.
The two gauge potentials are local to the polar chart. In particular,
a magnetic monopole need not have a single potential at both poles.
-/
namespace Theory.ThermalSphere
set_option autoImplicit false
open Matrix Curvature
variable {A : Type*} [CommRing A] [Algebra ℝ A]

def ScalarEquation (δ : Fin 4 → Derivation ℝ A A) (g gi : Tensor A) (r u : A)
    (F H : Tensor A) : Prop :=
  12 * Maxwell.covDiv δ (leviCivita δ g gi) gi (gradient δ r u) =
    3 * r^3 * Maxwell.invariant gi F + r * Maxwell.invariant gi H

structure Equations (δ : Fin 4 → Derivation ℝ A A) (g gi : Tensor A) (r u : A)
    (F H : Tensor A) : Prop where
  commuting : Commuting δ
  symmetric : gᵀ = g
  inverse : g * gi = 1
  reciprocal : r*u = 1
  first : ∃ α, F = Maxwell.fieldStrength δ α
  second : ∃ β, H = Maxwell.fieldStrength δ β
  electric : Maxwell.current δ (leviCivita δ g gi) gi (r^3 • F) = 0
  magnetic : Maxwell.current δ (leviCivita δ g gi) gi (r • H) = 0
  scalar : ScalarEquation δ g gi r u F H
  einstein : (4:A) • ricci δ (leviCivita δ g gi) = rhs g gi r (gradient δ r u) F H

variable {δ : Fin 4 → Derivation ℝ A A} {r f a b C D s c t Z X P : A}

theorem two_cancel {x y : A} (e : 2*x = 2*y) : x = y := by
  have k : (algebraMap ℝ A (1/2:ℝ))*2 = 1 := by
    rw [← map_ofNat (algebraMap ℝ A) 2,←map_mul]
    norm_num
  simpa only [← mul_assoc,k,one_mul] using congrArg (algebraMap ℝ A (1/2:ℝ) * ·) e

theorem four_cancel {x y : A} (e : 4*x = 4*y) : x = y := by
  apply two_cancel
  apply two_cancel
  linear_combination e

theorem Chart.scalar_iff (h : Chart δ r f a b C s c t Z) (hd : C*D = 1) (X P : A) :
    ScalarEquation δ (metric r f C s) (inverse (2*b) f D t) r (2*b)
      (field X 0) (field 0 (P*s)) ↔
    12*((2*b)*(a-b*f)) = (D*P)^2 - 3*(r^2*X^2) := by
  have hu := h.radial
  have hs := h.angular
  have v : D*t*(P*s) = D*P := by grind
  rw [ScalarEquation,h.wave hd,invariant,invariant,v]
  constructor
  · intro e
    apply two_cancel
    have m := congrArg (r * ·) e
    grind
  intro e
  grind

/-- The scalar equation and the angular Einstein equation determine
the magnetic flux and the radial derivative. -/
theorem balance (hd : C*D = 1) (R U : A) :
    (4*(1-C*U) = C*(R+(D*P)^2) ∧ 12*U = (D*P)^2-3*R) ↔
      P^2 = 3*C ∧ 4*U = D-R := by
  have e : 4*(1-C*U) = C*(R+(D*P)^2) ↔ 4*(D-U) = R+(D*P)^2 := by
    constructor
    · intro v
      linear_combination D * v + (4*U+R+(D*P)^2) * hd
    intro v
    linear_combination C * v - 4 * hd
  rw [e]
  constructor
  · rintro ⟨v,w⟩
    have z : (D*P)^2 = 3*D := by
      apply four_cancel
      linear_combination -3*v - w
    have z' : P^2 = 3*C := by grind
    exact ⟨z',by linear_combination -v - z⟩
  rintro ⟨v,w⟩
  have z : (D*P)^2 = 3*D := by grind
  exact ⟨by linear_combination -w - z,by linear_combination 3*w - z⟩

theorem Chart.balance_iff (h : Chart δ r f a b C s c t Z) (hd : C*D = 1) (X P : A) :
    let g := metric r f C s
    let gi := inverse (2*b) f D t
    let F := field X 0
    let H := field 0 (P*s)
    ((4:A) • ricci δ (leviCivita δ g gi) = rhs g gi r (gradient δ r (2*b)) F H ∧
      ScalarEquation δ g gi r (2*b) F H) ↔
    4*Z = r^2*X^2+(D*P)^2 ∧ P^2 = 3*C ∧ 4*((2*b)*(a-b*f)) = D-r^2*X^2 := by
  dsimp only
  rw [h.log_gradient,h.gravity_iff hd,h.scalar_iff hd,and_assoc,
    show 2*C*b*(a-b*f) = C*((2*b)*(a-b*f)) by ring,balance hd]

end Theory.ThermalSphere
