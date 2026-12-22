import CheckSpatial
import math.WilsonPrediction

/-!
# Detecting a change of the energy increment from the two walls

Use an ordinary least-squares score under the Wilson probability. A trial
observable may depend on both walls and may be chosen separately in each
box. Reflection positivity identifies the exact best score, including the
mixed term between two different times.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
noncomputable section
open YangMills
open Wilson Wilson.ObservablePhases Mirror Reflected Reflected.EuclideanData
open WilsonHankel WilsonPairing WilsonResampling
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

namespace WallResponse
variable {g : GaugeGroup} {l : ℕ+} {T : ℕ}
variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)

/-- The two planes include only spatial links. -/
def OnWalls (T : ℕ) (a : C(Configuration g l,ℂ)) : Prop :=
  ∀ U V, EqOn U V (walls l T) → a U = a V

/-- The maximum is attained by a continuous function of the two planes.
The bound includes the mean and works for uncentered observations. -/
theorem best_score (e : l.val = 2*T) (f : C(Configuration g l,ℂ))
    (v : ∀ U V, EqOn U V (front l T ∪ walls l T) → f U = f V) :
    IsGreatest {s : ℝ | ∃ a, OnWalls T a ∧ score (wilsonLaw g l β ν) f a = s}
      (Spatial.innerAt ν β f f) := by
  let μ := productLaw l ν
  have : μ.IsMulRightInvariant := WilsonLocal.haar_right μ
  let D := density (action g l β)
  let p : ∀ U, 0 < D U := density_pos _
  let R := resample μ D p (front l T)
  have diff (a : C(Configuration g l,ℂ)) (w : OnWalls T a) :
      fitError μ p (front l T) f a =
        Spatial.innerAt ν β f f - score (wilsonLaw g l β ν) f a := by
    rw [Spatial.innerAt,mirror_variance ν β e f v,law_eq]
    exact fitError_eq μ p f (fun U V h => w U V (h.mono (outside l T)))
  constructor
  · let a : C(Configuration g l,ℂ) :=
      ⟨fun U => ⟨R (realPart f) U, R (imagPart f) U⟩,
        Complex.equivRealProdCLM.symm.continuous.comp
          ((R (realPart f)).continuous.prodMk (R (imagPart f)).continuous)⟩
    have w : OnWalls T a := by
      intro U V h
      apply Complex.ext
      · exact wall_projection μ D p (front_local e g β)
          (f := realPart f) (fun x y q => congrArg Complex.re (v x y q)) U V h
      · exact wall_projection μ D p (front_local e g β)
          (f := imagPart f) (fun x y q => congrArg Complex.im (v x y q)) U V h
    refine ⟨a,w,?_⟩
    have z : fitError μ p (front l T) f a = 0 := by
      change mean μ D ((R (realPart f) - R (realPart f)) * (R (realPart f) - R (realPart f))) +
        mean μ D ((R (imagPart f) - R (imagPart f)) * (R (imagPart f) - R (imagPart f))) = 0
      simp
    exact (sub_eq_zero.mp ((diff a w).symm.trans z)).symm
  · rintro _ ⟨a,w,rfl⟩
    exact sub_nonneg.mp ((diff a w) ▸ fitError_nonneg μ p (front l T) f a :
      0 ≤ Spatial.innerAt ν β f f - score (wilsonLaw g l β ν) f a)

variable {C : WilsonFamily g} {B : Maxwell.Reference g}
  (D : WilsonData B C) {w : Raw C} (hw : w ∈ Future C)
  (k : ℕ) (p : ℕ → ℕ) (b : ℕ × ℕ) (c : WilsonTrajectory B C)

open Spatial
include hw c in
theorem mixed_increment (i j : ℕ) (a : Visible C w k (p b.1) b.2)
    (h : i+j ≤ horizon C k (p b.1)) :
    let f := fun r => insertionDelta D b.2 (p b.1) k r w
    innerAt C.haar (C.beta b.2 (p b.1)) (f (i+2*j)) (f i) = measured D p k w b (i+j) := by
  have z := Spatial.move D hw b.2 (p b.1) k ⟨0,rfl⟩ (i+j) i j
  rw [displacedPair,displacedPair,zero_translate,zero_translate,
    show i+j+j = i+2*j by omega] at z
  exact z.trans (increment_norm D hw k p b c (i+j) a h)

/-- Trial functions use only the walls. The target is a time difference
with an arbitrary real coefficient and an arbitrary even displacement. -/
def scores (w : Raw C) (i j : ℕ) (q : ℝ) : Set ℝ :=
  let m := p b.1
  let N := b.2
  let f := fun r => insertionDelta D N m k r w
  let law := wilsonLaw g (C.period m * C.denominator N) (C.beta N m) C.haar
  {s | ∃ a, OnWalls (half C N m) a ∧ score law (f (i+2*j) - q • f i) a = s}
include hw c in
theorem scores_max (i j : ℕ) (q : ℝ) (a : Visible C w k (p b.1) b.2)
    (h : i+2*j ≤ horizon C k (p b.1)) :
    let v := measured D p k w b
    IsGreatest (scores D k p b w i j q) (v (i+2*j) - 2*q*v (i+j) + q^2*v i) := by
  have := C.probability
  have := C.invariantHaar
  let N := b.2
  let m := p b.1
  let l := C.period m * C.denominator N
  let f := fun r => insertionDelta D N m k r w
  let β := C.beta N m
  have : IsProbabilityMeasure (wilsonLaw g l β C.haar) := by
    rw [law_eq]
    exact tilt_prob _ _ (density_pos _)
  have vis (r : ℕ) (hr : r ≤ horizon C k (p b.1))
      (U V : Configuration g l) (e : EqOn U V (front l (half C N m))) : f r U = f r V :=
    congrArg₂ (· - ·) (front_visible a (r+1) (by omega) U V e)
      (front_visible a r (by omega) U V e)
  have d := best_score C.haar β (even_period c N m) (f (i+2*j) - q • f i) (by
    intro U V e
    have t := e.mono subset_union_left
    simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,vis _ h U V t,
      vis i (by omega) U V t])
  have z := mixed_increment D hw k p b c i j a (by omega)
  have u := increment_norm D hw k p b c (i+2*j) a h
  have v := increment_norm D hw k p b c i a (by omega)
  have t : innerAt C.haar β (f (i+2*j) - q • f i) (f (i+2*j) - q • f i) =
      measured D p k w b (i+2*j) - 2*q*measured D p k w b (i+j) +
        q^2*measured D p k w b i := by
    dsimp only [innerAt] at z u v ⊢
    rw [sub_left,sub_right,scale_left,sub_right,scale_right,scale_right,
      reflect_swap C.haar l β (f i) (f (i+2*j))]
    unfold f β N m
    rw [z,u,v]
    ring
  rw [t] at d
  exact d

end WallResponse

namespace MatchedModel
open Real WallResponse

variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

/-- Shift the measurement index only, leaving period and cutoff unchanged. -/
def laterBox (j : ℕ) (x : ℕ × ℕ × ℕ) := (x.1+j,x.2)

theorem laterBox_tendsto (j : ℕ) : Tendsto (laterBox j) lateBoxes lateBoxes := by
  intro s hs
  rw [Filter.mem_map]
  apply eventually_curry_iff.mpr
  exact (tendsto_add_atTop_nat j).eventually
    (eventually_curry_iff.mp (show ∀ᶠ x in lateBoxes, x ∈ s from hs))

def wallScores (j : ℕ) (q : ℝ) (x : ℕ × ℕ × ℕ) : Set ℝ :=
  scores M.data.lattice 1 M.data.periods x.2 M.probe x.1 j q

theorem zero_score (j : ℕ) (q : ℝ) (x : ℕ × ℕ × ℕ) : 0 ∈ M.wallScores j q x := by
  refine ⟨0,fun _ _ _ => rfl,?_⟩
  simp [score,moment]

end MatchedModel

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.WallResponse.best_score
#print axioms WilsonPublicCheck.WallResponse.scores_max
