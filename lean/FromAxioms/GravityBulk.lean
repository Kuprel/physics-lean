import FromAxioms.ActionScale
import FromAxioms.OddContractions

/-!
# Four-derivative pure gravity, modulo the lowest-order field equation

Work with constant coefficients, a metric connection without torsion,
zero cosmological constant and no matter. In the local derivative
expansion a curvature costs two derivatives. The only possibilities
at order four are curvature squared and two derivatives of one
curvature. Metric contractions are parallel. Leaving the outer
derivative uncontracted gives the vector whose divergence is the
second type of term. No derivative interchange is required.

RiemannSquare.no_trace and RicciTraces.traced reduce the metric
contractions. OddContractions.pontryagin_only handles one alternating
tensor. The two-alternating Euler contraction is EulerDensity.identity.
The normalization of the parity-odd term is absorbed into its coefficient.
-/
namespace FromAxioms.GravityBulk
noncomputable section
open Matrix Curvature FirstOrderAction CharacteristicForm EulerPair EulerDensity
open PalatiniVariation

theorem order_four {r d : ℕ} (hr : 0 < r) (h : 2*r + d = 4) :
    (r = 1 ∧ d = 2) ∨ (r = 2 ∧ d = 0) := by omega

structure Coeff where
  riemann : ℝ
  ricci : ℝ
  scalar : ℝ
  odd : ℝ

variable {A : Type*} [CommRing A] [Algebra ℝ A]
  {D : I → Derivation ℝ A A} {G : I → Block A} {q g : Block A} {v : A}

theorem compatible (h : MetricFamily D G q g v) : Compatible (spatial D) (spatial G) g :=
  fun i => h.parallel i.succ

theorem volume (h : MetricFamily D G q g v) : Volume (spatial D) (spatial G) v :=
  fun i => h.volume i.succ

theorem divergence (h : MetricFamily D G q g v) (X : Fin 4 → A) :
    v * (∑ i, (spatial D i (X i) + (spatial G i).trace * X i)) =
      div D (fun i => v * X i) := by
  rw [div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz,volume h i,smul_eq_mul,smul_eq_mul]
  ring

/-- The covariant scalar Laplacian in particular is a surface term. -/
theorem box (h : MetricFamily D G q g v) (s : A) :
    let X := q *ᵥ (fun j => spatial D j s)
    v * (∑ i, (spatial D i (X i) + (spatial G i).trace * X i)) =
      div D (fun i => v * X i) := divergence h _

variable (D G q v) (c : Coeff)

def shift :=
  ActionScale.change q (ricci (spatial D) (spatial G))
    (algebraMap ℝ A (c.ricci + 4*c.riemann)) (algebraMap ℝ A (c.scalar - c.riemann))

def correction (J : Fin 4 → A) :=
  v * (c.riemann • kretschmann (spatial D) (spatial G) q +
    c.ricci • ricciSquared (spatial D) (spatial G) q +
    c.scalar • (Curvature.scalar (spatial D) (spatial G) q)^2) +
    c.odd • pontryagin D G + div D J

def characteristic :=
  c.riemann • (v * polynomial (spatial D) (spatial G) q) + c.odd • pontryagin D G

variable {D G q v}

theorem symmetric_shift (h : MetricFamily D G q g v) (ht : TorsionFree (spatial G)) :
    (shift D G q c)ᵀ = shift D G q c := by
  have hr : (ricci (spatial D) (spatial G))ᵀ = ricci (spatial D) (spatial G) := by
    ext i j
    exact ricci_symm _ _ g q (fun a b => h.commute a.succ b.succ) ht h.symm h.inverse
      (compatible h) j i
  simp only [shift,ActionScale.change,transpose_add,transpose_smul,transpose_mul,hr,
    inverse_symm g q h.symm h.inverse,Matrix.mul_assoc]

theorem split (h : MetricFamily D G q g v) (J : Fin 4 → A) :
    correction D G q v c J =
      characteristic D G q v c + div D J +
        v * pair (shift D G q c) (einstein (spatial D) (spatial G) g q) := by
  unfold correction characteristic shift polynomial ricciSquared
  rw [ActionScale.redefinition _ _ g q h.symm h.inverse]
  simp only [Algebra.smul_def,map_add,map_mul,map_ofNat,map_sub]
  ring

theorem shell (h : MetricFamily D G q g v) (ht : TorsionFree (spatial G))
    (hv : IsUnit v) (stat : Stationary (spatial D) (spatial G) g q v 0 1 0)
    (J : Fin 4 → A) :
    correction D G q v c J = characteristic D G q v c + div D J := by
  have he := (equation (spatial D) (spatial G) g q v (fun i j => h.commute i.succ j.succ) h.symm h.inverse
    ht (compatible h) hv (volume h) 0 1 0 transpose_zero).mp stat
  simp only [zero_smul,add_zero,smul_zero] at he
  rw [split c h,he]
  simp [pair]

/-- The connection change need not vanish. Its contribution is retained
in the surface current. -/
theorem field_change (h : MetricFamily D G q g v) (ht : TorsionFree (spatial G))
    (P : Conn 4 A) (J : Fin 4 → A) :
    correction D G q v c J -
      first (spatial D) (spatial G) P g q v (shift D G q c) 0 1 0 =
    characteristic D G q v c + div D (fun i => J i - pair (v • q) (current P i)) := by
  rw [split c h,bulk_boundary _ _ _ g q v h.inverse ht (compatible h) (volume h)]
  simp only [zero_smul,add_zero,smul_zero,sub_zero,div,boundary,map_sub,Finset.sum_sub_distrib]
  ring

theorem div_derivative (hd : Commuting D) (J : Fin 4 → A) :
    D 0 (div D J) = div D (fun i => D 0 (J i)) := by
  rw [div,map_sum]
  exact Finset.sum_congr rfl fun i _ => hd 0 i.succ _

theorem div_linear (D : I → Derivation ℝ A A) (a b : ℝ) (X Y Z : Fin 4 → A) :
    a • div D X + b • div D Y + div D Z =
      div D (fun i => a • X i + b • Y i + Z i) := by
  simp only [div,map_add,Derivation.map_smul,Finset.sum_add_distrib,Finset.smul_sum]

def surface (D : I → Derivation ℝ A A) (G : I → Block A)
    (q : Block A) (v : A) (P : Conn 4 A) (J : Fin 4 → A) (i : Fin 4) :=
  c.riemann • (4 * flux (paired D G (pairing v q)) i) +
    c.odd • flux (paired D G tracePair) i +
    D 0 (J i - pair (v • q) (current P i))

/-- There is no independent four-derivative bulk response in this sector,
to first order in the coefficients. For a vanishing integrated flux
the variation of the corrected action vanishes. -/
theorem four_derivative (h : MetricFamily D G q g v) (ht : TorsionFree (spatial G))
    (P : Conn 4 A) (J : Fin 4 → A) :
    D 0 (correction D G q v c J -
      first (spatial D) (spatial G) P g q v (shift D G q c) 0 1 0) =
      div D (surface c D G q v P J) := by
  rw [field_change c h ht,characteristic,map_add,map_add,Derivation.map_smul,
    Derivation.map_smul,euler_variation h ht,pontryagin_variation D G h.commute,
    div_derivative h.commute,div_linear]
  rfl

theorem no_bulk (h : MetricFamily D G q g v) (ht : TorsionFree (spatial G))
    (P : Conn 4 A) (J : Fin 4 → A) (integrate : A →ₗ[ℝ] ℝ)
    (closed : integrate (div D (surface c D G q v P J)) = 0) :
    integrate (D 0 (correction D G q v c J)) =
      integrate (D 0 (first (spatial D) (spatial G) P g q v (shift D G q c) 0 1 0)) := by
  rw [← sub_eq_zero,← map_sub,← map_sub,four_derivative c h ht,closed]

end
end FromAxioms.GravityBulk
