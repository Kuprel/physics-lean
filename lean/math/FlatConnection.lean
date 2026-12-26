import math.Curvature

/-!
# Levi-Civita connection of a flat spatial slicing in proper time
-/
namespace Theory.FlatExpansion
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section

open Curvature Matrix

variable {A : Type*} [CommRing A]

abbrev Tensor (A : Type*) := Matrix (Fin 4) (Fin 4) A

def isotropic (x y : A) : Tensor A :=
  diagonal (fun i => if i = 0 then x else y)

def metric (a : A) := isotropic (-1) (a^2)

/-- Only Γ⁰ᵢⱼ = a² H δᵢⱼ and Γⁱ₀ⱼ = Γⁱⱼ₀ = H δⁱⱼ survive. -/
def connection (a H : A) (c : Fin 4) : Tensor A :=
  Matrix.of fun i j =>
    if i = 0 then if c = j ∧ j ≠ 0 then a^2*H else 0
    else if (c = 0 ∧ i = j) ∨ (j = 0 ∧ i = c) then H else 0

theorem inverse {a b : A} (hi : a*b = 1) : metric a * metric b = 1 := by
  unfold metric isotropic
  rw [diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    rw [diagonal_apply_eq, one_apply_eq]
    split
    · simp
    · rw [← mul_pow, hi, one_pow]
  · simp [h]

theorem torsion (a H : A) : TorsionFree (connection a H) := by
  intro c i j
  by_cases h : i = 0
  · by_cases e : c = j
    · rw [e]
    · simp [connection, h, e, Ne.symm e]
  · simp only [connection, of_apply, ite_eq_right h, or_comm]

variable [Algebra ℝ A] {δ : Fin 4 → Derivation ℝ A A} {a b H K : A}

/-- Only the time coordinate differentiates homogeneous scalars. -/
def TimeDerivative (δ : Fin 4 → Derivation ℝ A A) (x y : A) :=
  ∀ i, δ i x = if i = 0 then y else 0

set_option maxHeartbeats 800000 in
theorem compatible (ha : TimeDerivative δ a (a*H)) :
    Compatible δ (connection a H) (metric a) := by
  intro c
  ext i j
  have hz (j : Fin 3) : (0:Fin 4) ≠ j.succ := (Fin.succ_ne_zero j).symm
  unfold TimeDerivative at ha
  cases c using Fin.cases <;> cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Function.swap, metric, isotropic, dMat, diagonal_apply, diagonal_mul, mul_diagonal,
      connection, hz] <;>
      (try split_ifs) <;> (try subst_vars; contradiction) <;> (try simp [Function.swap, ha,Derivation.leibniz_pow]) <;> ring

theorem connection_eq (hi : a*b = 1) (ha : TimeDerivative δ a (a*H)) :
    connection a H = leviCivita δ (metric a) (metric b) := by
  exact funext (leviCivita_unique _ _ _ _ (by simp [metric,isotropic]) (inverse hi)
    (torsion a H) (compatible ha))

end
end Theory.FlatExpansion
