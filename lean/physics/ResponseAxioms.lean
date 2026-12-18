import math.ResponseEstimates
import math.WorkReadings
import physics.Axioms

/-! # Work and response measurements

These predicates describe the specified experiment. Each application
supplies the relevant hypotheses or proves them for its own data.
-/

section
namespace Theory
noncomputable section
open Set Axioms FiniteGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : E →ₗ[ℝ] E} {W : E → ℝ} {F : ℝ → E → E}
  {I : Type*} {s : I → Set ℝ} {g : I} {vac : ℝ}

/-- A47. Work is a potential difference. -/
def Axioms.A47 (B : E →ₗ[ℝ] E) (W : E → ℝ) : Prop :=
  WorkReadings.conservative B W

/-- A48. The zero-frequency force agrees with the static response. -/
def Axioms.A48 (B : E →ₗ[ℝ] E) (F : ℝ → E → E) : Prop :=
  ∀ x v, inner ℝ (F 0 x) v = inner ℝ (B x) v

/-- A49. Force changes linearly with squared frequency. -/
def Axioms.A49 (F : ℝ → E → E) : Prop :=
  ∀ u, 0 ≤ u → ∀ x v, inner ℝ (F 0 x - F u x) v = u * inner ℝ x v

/-- Work and force readings on the same system. -/
def Axioms.WorkCalibration (B : E →ₗ[ℝ] E) (W : E → ℝ) (F : ℝ → E → E) : Prop :=
  Axioms.A47 B W ∧ Axioms.A48 B F ∧ Axioms.A49 F

end
end Theory
end

section
namespace Theory
noncomputable section
open Axioms

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A50. The response solves the equilibrium equation. -/
def Axioms.A50 (H : W →L[ℝ] W) (R : V →L[ℝ] W) (B : V →L[ℝ] W) : Prop :=
  ∀ x, H (R x) = B x

/-- A51. The heavy operator obeys a lower norm bound. -/
def Axioms.A51 (K : ℝ) (H : W →L[ℝ] W) : Prop :=
  ∀ z, K * ‖z‖ ≤ ‖H z‖

/-- A52. The coupling gain product is bounded by one. -/
def Axioms.A52 (A : W →L[ℝ] V) (B : V →L[ℝ] W) : Prop :=
  ‖A‖ * ‖B‖ ≤ 1

structure Axioms.HeavyResponse (K : ℝ) (H : W →L[ℝ] W) (R : V →L[ℝ] W)
    (A : W →L[ℝ] V) (B : V →L[ℝ] W) : Prop where
  equilibrium : Axioms.A50 H R B
  work : Axioms.A51 K H
  gains : Axioms.A52 A B
end
end Theory
end
