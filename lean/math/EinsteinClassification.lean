import math.EinsteinNormalChart

/-!
# A two-parameter theorem for operators on smooth Lorentzian metrics

A local rule is given in normal coordinates by the second-order
natural tensor test of Lovelock. A field operator implements the rule
if, in every normal chart, its value at the center is that rule on the
second metric derivatives. This definition makes no reference to Ricci
or to Einstein's equation.

Every rule determines exactly one operator on the entire smooth metric,
independently of the chosen chart. Conversely every pair of coefficients
occurs, and the two coefficients are globally unique.
-/
namespace Theory.EinsteinGeometry
noncomputable section
open Matrix Realization FirstOrderAction
open Lovelock (Idx V Natural)

structure LorentzMetric where
  patch : Patch 4 F
  standard : patch.δ = D
  frames : ∀ p, ∃ B : Null.Form 3, Null.Frame ((point p).mapMatrix patch.g) B

namespace LorentzMetric
abbrev Operator := LorentzMetric → Mat 4 F

/-- The complete normal-coordinate test, imposed only at chart centers
where the metric is diagonal with signs (-,+,+,+) and ∂g vanishes. -/
def Implements (R : Operator) (T : Natural) : Prop :=
  ∀ (M : LorentzMetric) (X : Chart), NormalAt (X.pull M.patch) atZero →
    ∀ i j, atZero (X.overlap.low (R M) i j) = T.components (jetAt (X.pull M.patch) atZero) i j

def Admissible (R : Operator) : Prop := ∃ T, Implements R T

def combination (a b : ℝ) : Operator := fun M => a • M.patch.g + b • M.patch.G

theorem combination_value (a b : ℝ) (M : LorentzMetric) (X : Chart) :
    X.overlap.low (combination a b M) =
      a • (X.pull M.patch).g + b • (X.pull M.patch).G := by
  have e : (X.pull M.patch).G = X.overlap.low M.patch.G := by
    unfold Patch.G Patch.connection
    rw [M.standard]
    exact X.overlap.metric_einstein M.patch.symm M.patch.right
  rw [e]
  change X.overlap.low (a • M.patch.g + b • M.patch.G) =
    a • X.overlap.low M.patch.g + b • X.overlap.low M.patch.G
  simp only [CoordinateChange.Overlap.low,map_add,map_smul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul]

theorem realize (T : Natural) : Implements (combination T.offset T.slope) T := by
  intro M X h i j
  rw [combination_value,h.classification]

/-- Transport out of a normal chart by the very same change of
basis. This proves uniqueness even among operators with unrestricted
behavior away from the test centers. -/
theorem local_to_global {R S : Operator} {T : Natural}
    (r : Implements R T) (s : Implements S T) : R = S := by
  funext M
  apply Matrix.ext
  intro i j
  apply point_separates
  intro p
  obtain ⟨B,hb⟩ := M.frames p
  obtain ⟨X,hx,he,hn⟩ := Chart.normal_chart M.patch M.standard p B hb
  have e : atZero.mapMatrix (X.overlap.low (R M)) =
      atZero.mapMatrix (X.overlap.low (S M)) := by
    ext k l
    exact (r M X hn k l).trans (s M X hn k l).symm
  rw [X.evaluation,X.evaluation,hx,he] at e
  exact congrArg (fun N => N i j) (hb.cancel e)

theorem unique_operator (T : Natural) : ∃! R : Operator, Implements R T :=
  ⟨_,realize T,fun _ h => local_to_global h (realize T)⟩

theorem all_combinations (a b : ℝ) : Admissible (combination a b) := by
  refine ⟨Lovelock.canonical a b,?_⟩
  simpa only [Natural.flat_value,Natural.response_value] using realize (Lovelock.canonical a b)

/-- A whole smooth metric, for each prescribed second derivative
array, on which to compare two candidate operators. -/
def testMetric (q : Lovelock.Jet) : LorentzMetric :=
  ⟨realizing q 0,rfl,signature q 0⟩

theorem test_value (a b : ℝ) (q : Lovelock.Jet) (i j : Idx) :
    atZero (combination a b (testMetric q) i j) =
      a * Lovelock.eta i j + b * Lovelock.einstein q i j := by
  have h : NormalAt (testMetric q).patch atZero := Realization.normal q _
  have hq : jetAt (testMetric q).patch atZero = q := realize_second q _
  rw [combination,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,map_add,
    map_smul,map_smul,h.metric,h.einstein,hq,smul_eq_mul,smul_eq_mul]

theorem coefficients_unique {a b c d : ℝ}
    (e : combination a b = combination c d) : a = c ∧ b = d := by
  have w (q : Lovelock.Jet) := (test_value a b q 1 1).symm.trans
    ((congrArg (fun R : Operator => atZero (R (testMetric q) 1 1)) e).trans
      (test_value c d q 1 1))
  have f := w 0
  have s := w Lovelock.probeJet
  simp [Lovelock.einstein_zero,Lovelock.probeJet,Lovelock.unit_response,Lovelock.eta,
    Lovelock.sign] at f s
  exact ⟨f,by linarith⟩

/-- Classification on all smooth Lorentzian metrics on real
four-space. The coefficients are independent of the metric, the
evaluation point, its orthonormal frame and the source tensor. -/
theorem smooth_lovelock (R : Operator) :
    Admissible R ↔ ∃! c : ℝ × ℝ, ∀ M, R M = c.1 • M.patch.g + c.2 • M.patch.G := by
  constructor
  · rintro ⟨T,h⟩
    have e := local_to_global h (realize T)
    refine ⟨(T.offset,T.slope),congrFun e,?_⟩
    rintro ⟨a,b⟩ w
    have m : R = combination a b := funext w
    exact Prod.ext (coefficients_unique (m.symm.trans e)).1 (coefficients_unique (m.symm.trans e)).2
  · rintro ⟨⟨a,b⟩,h,_⟩
    have e : R = combination a b := funext h
    exact e.symm ▸ all_combinations a b

end LorentzMetric
end
end Theory.EinsteinGeometry
