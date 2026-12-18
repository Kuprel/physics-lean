import math.EinsteinOperator

/-!
# Coordinate covariance and locality of a rule on actual metrics

The following tests refer to values on smooth metrics and their
pullbacks, to partial derivatives through order two, and to ordinary
covariant divergence. No transformation or conservation property of a
formal Taylor coefficient is imposed. The inverse matrix is included
as a redundant input so that the component formula can be polynomial.
-/
namespace Theory.EinsteinGeometry.LorentzMetric
noncomputable section
open Matrix Realization FirstOrderAction
open Lovelock (Idx V Data Tensor Jet Matrix4 sign eta axis)

def pull (M : LorentzMetric) (X : Chart) : LorentzMetric where
  patch := X.pull M.patch
  standard := rfl
  frames p := by
    obtain ⟨B,hb⟩ := M.frames (X.f p)
    let J := (point p).mapMatrix X.overlap.J
    let K := (point p).mapMatrix X.overlap.K
    have k : J * K = 1 := by unfold J K; rw [← map_mul,X.overlap.inv,map_one]
    refine ⟨K * B,?_⟩
    have e : (point p).mapMatrix (X.pull M.patch).g =
        Jᵀ * (point (X.f p)).mapMatrix M.patch.g * J := by
      change (point p).mapMatrix (X.overlap.Jᵀ * X.overlap.pull.mapMatrix M.patch.g *
        X.overlap.J) = _
      rw [map_mul,map_mul]
      rfl
    rw [Null.Frame,e,Matrix.mul_assoc,Matrix.mul_assoc _ J,← Matrix.mul_assoc J,k,one_mul,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,← Matrix.mul_assoc,k,one_mul]
    exact hb

/-- Covariance under all global changes of coordinates, at all points. -/
def Covariant (R : Operator) : Prop :=
  ∀ (M : LorentzMetric) (X : Chart), R (M.pull X) = X.overlap.low (R M)

/-- The only inputs available to the formula at a point are the
metric, its inverse and its first two derivatives. -/
abbrev Inputs := Matrix4 × Data

def inputs (M : LorentzMetric) (p : V) : Inputs :=
  (fun i j => point p (M.patch.inv i j),
   fun i j => point p (M.patch.g i j),
   fun k i j => point p (D k (M.patch.g i j)),
   jetAt M.patch (point p))

def centered (q : Jet) : Inputs := (eta,Lovelock.normal q)

/-- The same formula applies at every point of every metric. We only
need C² regularity at data with g = η and zero first derivatives. -/
def Local (R : Operator) : Prop :=
  ∃ f : Inputs → Matrix4,
    (∀ q : Jet, ContDiffAt ℝ 2 f (centered q)) ∧
    ∀ (M : LorentzMetric) (p : V) (i j : Idx), f (M.inputs p) i j = point p (R M i j)

structure Geometric (R : Operator) : Prop where
  local_rule : Local R
  covariant : Covariant R
  symmetric : ∀ M : LorentzMetric, (R M)ᵀ = R M
  divergence : ∀ M : LorentzMetric, M.patch.div (R M) = 0

variable {M : LorentzMetric} {p : V}

theorem centered_inputs (h : NormalAt M.patch (point p)) :
    M.inputs p = centered (jetAt M.patch (point p)) := by
  refine Prod.ext (funext fun i => funext fun j => h.inverse i j)
    (Prod.ext (funext fun i => funext fun j => h.metric i j) (Prod.ext ?_ rfl))
  funext k i j
  have w := h.stationary k i j
  rw [M.standard] at w
  exact w

theorem combination_covariant (a b : ℝ) : Covariant (combination a b) := by
  intro M X
  rw [combination_value,combination,pull]

def exampleMetric (q : Jet) (r : Idx → Jet) : LorentzMetric :=
  ⟨realizing q r,rfl,signature q r⟩

theorem inputs_realized (q : Jet) (r : Idx → Jet) :
    (exampleMetric q r).inputs 0 = centered q := by
  rw [centered_inputs (M := exampleMetric q r) (p := 0) (Realization.normal q r),show jetAt (exampleMetric q r).patch (point 0) = q
    from realize_second _ _]

end
end Theory.EinsteinGeometry.LorentzMetric
