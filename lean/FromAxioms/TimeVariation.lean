import FromAxioms.TimeSample
import FromAxioms.TimeFlux

/-!
# Boost variation as a divergence

On a horizontal section the analytic rotation identity writes the
boost variation as a sum of time derivatives, up to terms proportional
to the depths. All terms are integrable before taking boundary values.
-/
namespace FromAxioms.TimeVariation
open Function Finset Complex
open BulkDistribution (Test)
open PlaneAction (boost)
open PlaneWard (generator X T)
open SliceSmooth (time space)
open TimePlane (place)
open TimeSample (sample slope)
open TimeFlux (Current)
open SectionDecay (Times Tests q)
open SliceMaps (restrict)
open SharpAnalytic (M D tube)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open FiniteTube (axis)
noncomputable section
variable {k : ℕ} {t : ℝ} {ht : Weak t} {s : Times k}

def slot (i : Fin k) (L : Test →L[ℝ] Test) (F : Tests k) := update F i (L (F i))

def gen := generator boost

theorem gen_read (f : Test) : gen f = time (X f) + T (space f) := by
  rw [gen,PlaneWard.gen,SharpBump.commute]
  change _ + (1:ℝ) • T (space f) = _
  rw [one_smul]

theorem time_read (r : ℝ) (f : Test) : restrict r (T f) = r • restrict r f := by
  apply Subtype.ext
  ext x
  change (1+|x|)^2 * T f (r,x) = r*((1+|x|)^2*f (r,x))
  rw [PlaneWard.T_read]
  ring

theorem q_move (r : Times k) (F : Tests k) (f : Test) (i : Fin k) (x : ℝ) :
    q (update r i x) (update F i f) = update (q r F) i (restrict x f) := by
  funext j
  by_cases h : j = i
  · subst j; simp only [q,update_self]
  simp only [q,update_of_ne h]

variable (A : Model ht)

theorem generator_value (p : axis s ∈ tube k) (F : Tests k) (i : Fin k) (r : Times k) :
    sample A s (slot i gen F) r =
      sample A s (slot i (time.comp X) F) r +
      (r i : ℂ) * sample A s (slot i space F) r := by
  simp only [sample,slot,SharpBoost.update_q,gen_read,ContinuousLinearMap.comp_apply,
    map_add,time_read,← SharpAnalytic.form_apply A (TimePlane.horizontal p r)]
  rw [ContinuousMultilinearMap.map_update_add,ContinuousMultilinearMap.map_update_smul,real_smul]

def current (p : axis s ∈ tube k) (F : Tests k) : Current k where
  J i := sample A s (slot i X F)
  d i r := slope A s i (slot i X F) r + sample A s (slot i (time.comp X) F) r
  decay i := TimeSample.decay A p _
  bound i := (TimeSample.slope_decay A p i _).add (TimeSample.decay A p _)
  slope i r := by
    have e := SharpAnalytic.moving A (TimePlane.horizontal p r) (q r F) i 1
      (SliceSmooth.smooth (X (F i)) (r i))
    simp only [sample,TimeSample.slope,slot,q_move,TimePlane.move,
      ContinuousLinearMap.comp_apply]
    simp only [SharpBoost.update_q]
    simpa only [one_mul] using e

def correction (s : Times k) (i : Fin k) (F : Tests k) (r : Times k) :=
  sample A s (slot i gen F) r - I * (s i:ℂ) * sample A s (slot i space F) r

theorem expand (p : axis s ∈ tube k) (F : Tests k) (i : Fin k) (r : Times k) :
    (current A p F).d i r =
      SharpBoost.term A i F r (place r s) + correction A s i F r := by
  rw [correction,generator_value A p]
  simp only [current,TimeSample.slope,sample,SharpBoost.term,slot,place]
  ring

theorem divergence (h : 2*t ≤ UniformClustering.radius) (p : axis s ∈ tube k)
    (F : Tests k) (r : Times k) :
    (current A p F).total r = ∑ i, correction A s i F r := by
  unfold Current.total
  simp_rw [expand]
  rw [sum_add_distrib,SharpBoost.identity A h F r (TimePlane.horizontal p r),zero_add]

theorem integrable (p : axis s ∈ tube k) (F : Tests k) (i : Fin k) :
    MeasureTheory.Integrable (correction A s i F) :=
  (TimeSample.decay A p _).integrable.sub
    ((TimeSample.decay A p _).integrable.const_mul _)

end
end FromAxioms.TimeVariation
