import math.TestLoss
import checks.CheckOddLoss

/-!
# Wilson walls tested with rational polynomials in matrix entries

Each test is a finite expression. Links outside the permitted set are
fixed to identity. The odd target is a difference of two values, so the
test score uses only two mixed moments and one polynomial square.
-/
namespace WilsonPublicCheck.SideMirror
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
attribute [local instance] Mirror.periodic_prob

variable {g : GaugeGroup} {l : ℕ+}

abbrev Index (g : GaugeGroup) (l : ℕ+) := Link l × Fin (g.n+1) × Fin (g.n+1)

def entries (i : Index g l) : C(Configuration g l,ℂ) :=
  ⟨fun U => (U i.1).1.1 i.2.1 i.2.2,
    (continuous_subtypeVal.comp (continuous_subtypeVal.comp
      (continuous_apply i.1))).matrix_elem i.2.1 i.2.2⟩

theorem separate (U V : Configuration g l) (e : ∀ i, entries i U = entries i V) : U = V := by
  funext k
  apply Subtype.ext
  apply Subtype.ext
  exact Matrix.ext fun i j => e (k,i,j)

abbrev Code (g : GaugeGroup) (l : ℕ+) := MatrixTests.Test (Index g l)

theorem countable_code : Countable (Code g l) := inferInstance

def hide (g : GaugeGroup) (A : Set (Link l)) : C(Configuration g l, Configuration g l) :=
  ⟨mask A, mask_continuous A⟩

theorem reads_hide (A : Set (Link l)) (a : C(Configuration g l,ℂ)) :
    Reads A (a.comp (hide g A)) := by
  intro U V h
  apply congrArg a
  funext i
  change mask A U i = mask A V i
  by_cases w : i ∈ A
  · simp only [mask,ite_eq_left w,h w]
  simp only [mask,ite_eq_right w]

theorem fixed_hide (A : Set (Link l)) {P : C(Configuration g l,ℂ)}
    (h : Reads A P) : P.comp (hide g A) = P := by
  apply ContinuousMap.ext
  intro U
  exact h _ _ fun i hi => ite_eq_left hi

def poly (A : Set (Link l)) (p : Code g l) :=
  (MatrixTests.eval entries p).comp (hide g A)

variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (f : C(Configuration g l,ℂ))

theorem poly_iff (A : Set (Link l)) (B : ℝ) :
    B < retained ν β A f ↔
      ∃ p, B < score (wilsonLaw g l β ν) f (poly A p) := by
  constructor
  · intro b
    obtain ⟨P,u,h⟩ := fit ν β A f
    rw [← h] at b
    exact MatrixTests.approximate entries separate (fixed_hide A u.1)
      (u.2 _ u.1) (fun a => u.2 _ (reads_hide A a)) b
  rintro ⟨p,h⟩
  exact h.trans_le ((retained_best ν β A f).2 ⟨_,reads_hide A _,rfl⟩)

variable (L : ℕ) (σ : Equiv.Perm Axis) (z : Site l) (T : ℕ)

def polyScore (p : Code g l) :=
  let A := (front l (2*L) ∪ walls l (2*L)) ∩ (coordinates σ z ⁻¹' walls l T)
  score (wilsonLaw g l β ν) (oddPart L (f.comp (restore σ z g))) (poly (commonLinks L A) p)

theorem polyScore_iff (B : ℝ) :
    B < oddScore ν β L σ z T f ↔ ∃ p, B < polyScore ν β f L σ z T p := by
  unfold oddScore polyScore
  exact poly_iff _ _ _ _ _

end
end WilsonPublicCheck.SideMirror

open WilsonPublicCheck.SideMirror
#print axioms entries
#print axioms separate
#print axioms countable_code
#print axioms hide
#print axioms reads_hide
#print axioms fixed_hide
#print axioms poly
#print axioms poly_iff
#print axioms polyScore
#print axioms polyScore_iff
