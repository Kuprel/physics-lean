import checks.CheckWallReferenceMass
import checks.CheckWallArrayGap

/-!
# The four-reading test at a general reference size

The ratio of the row length to square root time tends to twice k.
This turns the squared response of a single row detector into a
test at time power four.
-/
namespace WilsonPublicCheck.MatchedModel
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WallResponse Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
attribute [local instance] Mirror.periodic_prob
open WallDifferences SideMirror UnsolvedTargets UnsolvedTargets.Infrared
open Real RadialEnergy

variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) (i : SpaceAxis)
variable {R : ℝ → ℝ} {c δ α B : ℝ} {k J : ℕ}

theorem row_length_limit (k : ℕ) :
    Tendsto (fun x : Box => ((2*prescribed k x.1:ℕ):ℝ)/√(stamp x.1))
      lateBoxes (𝓝 (2*(k:ℝ))) := by
  have d : Tendsto (Prod.fst : Box → ℕ) lateBoxes atTop :=
    tendsto_atTop.2 fun a => eventually_curry_iff.mpr
      ((eventually_ge_atTop a).mono fun _ e => Eventually.of_forall fun _ => e)
  have w := ((prescribed_limit k).comp d).sqrt
  rw [show 4*(k:ℝ)^2 = (2*(k:ℝ))^2 by ring,Real.sqrt_sq (by positivity)] at w
  refine w.congr fun x => ?_
  rw [Function.comp_apply,Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]

def rowSize (R : ℝ → ℝ) (k n : ℕ) := ((2*prescribed k n:ℕ):ℝ) * (R (stamp n)/(stamp n)^4)

theorem row_pos (h : Energy.Scale M R c) (p : 0 < k) (n : ℕ) :
    0 < rowSize R k n := by
  have u := h.pos (stamp n) (by unfold stamp; linarith)
  have v := stamp_pos n
  have a : 0 < prescribed k n := WallScale.positive p v
  unfold rowSize
  positivity

theorem row_limit (h : Energy.Scale M R c) (p : 0 < k) :
    Tendsto (fun x : Box => M.excess (stamp x.1) / rowSize R k x.1)
      lateBoxes (𝓝 (c/(2*(k:ℝ)))) := by
  have w := (M.reference_limit h).div (row_length_limit k) (by positivity)
  refine w.congr fun x => ?_
  have v := stamp_pos x.1
  have u := h.pos (stamp x.1) (by unfold stamp; linarith)
  have a : 0 < prescribed k x.1 := WallScale.positive p v
  simp only [Pi.div_apply,rowSize,Energy.size]
  field_simp
  rw [Real.sq_sqrt v.le]

def spectralSeed (R : ℝ → ℝ) (k J : ℕ) (δ : ℝ) (x : Box) : Prop := by
  let C := M.run.family
  let b := x.2
  let m := M.data.periods b.1
  let w := prescribed k x.1
  let L := 2*w
  let T := half C b.2 m
  let z := M.gridStep b i.property 1
  let σ := Equiv.swap timeAxis i.val
  let β := C.beta b.2 m
  exact ∃ y a, Reads (patch σ y (w*(C.denominator b.2).val) T) a ∧
    ∃ B : ℝ, 0 < B ∧ seedBound C.haar β z L (a.comp (frame σ G.val y)) B ∧
      δ*(R (stamp x.1)/(stamp x.1)^4)*B ≤
        (cross (sample C.haar β z (M.singleInsertion b x.1)
          (a.comp (frame σ G.val y))) L (J*L) 0)^2

theorem row_box (p : 0 < k) (x : Box) :
    M.spectralSeed i R k J δ x ↔
      M.seedBox i k J (δ*rowSize R k x.1 / M.excess (stamp x.1)) x := by
  have a := stamp_pos x.1
  have y := M.excess_pos a
  have u : 0 < prescribed k x.1 := WallScale.positive p a
  have v : 0 < ((2*prescribed k x.1:ℕ):ℝ) := by positivity
  have e (B A : ℝ) :
      δ*rowSize R k x.1/M.excess (stamp x.1)*M.excess (stamp x.1)*B ≤
          ((2*prescribed k x.1:ℕ):ℝ)*A^2 ↔ δ*(R (stamp x.1)/(stamp x.1)^4)*B ≤ A^2 := by
    rw [div_mul_cancel₀ _ y.ne',rowSize,mul_left_comm δ, mul_assoc, mul_le_mul_iff_right₀ v]
  simp only [spectralSeed,seedBox,seedTrial,e]

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.row_length_limit
#print axioms WilsonPublicCheck.MatchedModel.rowSize
#print axioms WilsonPublicCheck.MatchedModel.row_pos
#print axioms WilsonPublicCheck.MatchedModel.row_limit
#print axioms WilsonPublicCheck.MatchedModel.spectralSeed
#print axioms WilsonPublicCheck.MatchedModel.row_box
