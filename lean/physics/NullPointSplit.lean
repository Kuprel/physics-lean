import math.NullProbeBoost
import physics.LightFrontAlgebra

/-!
# Vacuum subtraction and point splitting

The normalized Weyl characteristic function uses the given state and
the vacuum on the same Hilbert space. Its mixed second derivative gives
the normal ordered two-point function of the two smeared observables.
Differentiate the finite point-split remainder in the two null arguments
and restrict to the diagonal to obtain the canonical null stress.
-/
namespace Theory.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

abbrev Space (C : Cut) := States C.space
abbrev Observable (C : Cut) := ℝ → Space C →L[ℂ] Space C

variable {C : Cut}

def field (C : Cut) (e : One) : Observable C := fun r => C.W ((I * r) • e)

def product (P Q : Observable C) (r b : ℝ) (v w : Space C) :=
  ⟪v,P r (Q b w)⟫_ℂ

def characteristic (x : Space C) (P Q : Observable C) (r b : ℝ) :=
  (product P Q r b x x / product P Q r b (C.coherent 0) (C.coherent 0)).re

def normal (x : Space C) (P Q : Observable C) :=
  -deriv (fun r => deriv (characteristic x P Q r) 0) 0

def regulated (x : Space C) (ℏ : ℝ) (z : ℂ) (w v a : ℝ) (n : ℕ) :=
  normal x (field C (probe C ℏ z w 0 n)) (field C (probe C ℏ z v a n))

def covariance (x : Space C) (ℏ : ℝ) (z : ℂ) (w v : ℝ) :=
  limUnder atTop (regulated x ℏ z w v 0)

def first (x : Space C) (ℏ : ℝ) (z : ℂ) (u v : ℝ) :=
  deriv (fun w => covariance x ℏ z w v) u

def stress (x : Space C) (ℏ : ℝ) (u : ℝ) (z : ℂ) :=
  deriv (first x ℏ z u) u

def Twice (x : Space C) (P Q : Observable C) :=
  (∀ r, DifferentiableAt ℝ (characteristic x P Q r) 0) ∧
    DifferentiableAt ℝ (fun r => deriv (characteristic x P Q r) 0) 0

/-- Local ultraviolet and infrared regularity. Changing the finite origin
of the rapidity cutoff leaves the same point-split remainder. -/
structure SmoothAt (x : Space C) (ℏ : ℝ) (z : ℂ) : Prop where
  smeared : ∀ w v a n, Twice x (field C (probe C ℏ z w 0 n)) (field C (probe C ℏ z v a n))
  limit : ∀ w v a, Tendsto (regulated x ℏ z w v a) atTop (𝓝 (covariance x ℏ z w v))
  left : ∀ u v, DifferentiableAt ℝ (fun w => covariance x ℏ z w v) u
  mixed : ∀ u, DifferentiableAt ℝ (first x ℏ z u) u

theorem vacuum_ne (C : Cut) (e f : One) (r b : ℝ) :
    product (field C e) (field C f) r b (C.coherent 0) (C.coherent 0) ≠ 0 := by
  rw [product,field,field,C.W_apply,map_smul,C.W_apply,inner_smul_right,
    inner_smul_right,C.coherent_inner]
  exact mul_ne_zero (exp_ne_zero _) (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _))

theorem vacuum_normal (C : Cut) (e f : One) :
    normal (C.coherent 0) (field C e) (field C f) = 0 := by
  have a : characteristic (C.coherent 0) (field C e) (field C f) = fun _ _ => 1 := by
    funext r b
    rw [characteristic,div_self (vacuum_ne C e f r b),one_re]
  simp [normal,a]

theorem vacuum_regulated (C : Cut) (ℏ : ℝ) (z : ℂ) (w v a : ℝ) :
    regulated (C.coherent 0) ℏ z w v a = fun _ => 0 :=
  funext fun _ => vacuum_normal _ _ _

theorem vacuum_covariance (C : Cut) (ℏ : ℝ) (z : ℂ) :
    covariance (C.coherent 0) ℏ z = fun _ _ => 0 := by
  funext w v
  rw [covariance,vacuum_regulated]
  exact tendsto_const_nhds.limUnder_eq

theorem vacuum_first (C : Cut) (ℏ : ℝ) (z : ℂ) (u : ℝ) :
    first (C.coherent 0) ℏ z u = fun _ => 0 := by
  funext v
  simp [first,vacuum_covariance]

theorem vacuum_stress (C : Cut) (ℏ u : ℝ) (z : ℂ) :
    stress (C.coherent 0) ℏ u z = 0 := by
  simp [stress,vacuum_first]

theorem vacuum_smooth (C : Cut) (ℏ : ℝ) (z : ℂ) : SmoothAt (C.coherent 0) ℏ z := by
  have a (e f : One) :
      characteristic (C.coherent 0) (field C e) (field C f) = fun _ _ => 1 := by
    funext r b
    rw [characteristic,div_self (vacuum_ne C e f r b),one_re]
  constructor <;> intros <;>
    simp [Twice,a,vacuum_regulated,vacuum_first,vacuum_covariance,tendsto_const_nhds]

end
end Theory.NullStress
