import math.GravityBulk
import math.MetricVolume

/-!
# The metric volume in the variation of the gravitational action
-/
namespace Theory.MetricDeterminant
noncomputable section
open Matrix Curvature CharacteristicForm
variable {A : Type*} [CommRing A] [Algebra ℝ A]
open EulerPair GravityBulk

/-- The variation-direction connection is chosen to preserve the metric.
In the four physical directions use the unique Levi-Civita connection. -/
def lift (D : I → Derivation ℝ A A) (g q : Block A) : I → Block A :=
  Fin.cons ((1/2 : ℝ) • (q * dMat (D 0) g)) (leviCivita (spatial D) g q)

variable {g q : Block A} {D : I → Derivation ℝ A A} {v : A}

theorem parallel (hg : gᵀ = g) (hi : g*q = 1) (i : I) :
    dMat (D i) g = (lift D g q i)ᵀ * g + g * lift D g q i := by
  cases i using Fin.cases with
  | zero =>
    rw [lift,Fin.cons_zero,transpose_smul,transpose_mul,← dMat_transpose,hg,
      inverse_symm g q hg hi,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc _ q,
      inverse_left g q hi,Matrix.mul_one,← Matrix.mul_assoc,hi,Matrix.one_mul,← add_smul]
    norm_num
  | succ i => exact leviCivita_compatible (spatial D) g q hg hi i

theorem family (hd : Commuting D) (hg : gᵀ = g) (hi : g*q = 1)
    (hu : IsUnit v) (hv : v^2 = g.det ∨ v^2 = -g.det) :
    MetricFamily D (lift D g q) q g v :=
  ⟨hd,hg,hi,parallel hg hi,fun i => rate (D i) hi (parallel hg hi i) hu hv⟩

theorem torsion (D : I → Derivation ℝ A A) (hg : gᵀ = g) (q : Block A) :
    TorsionFree (spatial (lift D g q)) :=
  leviCivita_torsion_free (spatial D) g q hg

/-- The variation of the reduced four-derivative action for a family
of metrics in either determinant sign. The flux is explicit. -/
theorem classification (hd : Commuting D) (hg : gᵀ = g) (hi : g*q = 1)
    (hu : IsUnit v) (hv : v^2 = g.det ∨ v^2 = -g.det) (c : Coeff)
    (P : FirstOrderAction.Conn 4 A) (J : Fin 4 → A) :
    let G := lift D g q
    D 0 (GravityBulk.correction D G q v c J -
      PalatiniVariation.first (spatial D) (spatial G) P g q v (shift D G q c) 0 1 0) =
      div D (surface c D G q v P J) :=
  four_derivative c (family hd hg hi hu hv) (torsion D hg q) P J

end
end Theory.MetricDeterminant
