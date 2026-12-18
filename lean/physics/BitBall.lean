import math.BitBall
import physics.MeasuredBall

namespace Theory
noncomputable section
open Set Metric StateCount QuantumTheory ModelOperations Reconstruction
open Axioms PairTables BitChart
open scoped RealInnerProductSpace

namespace Reconstruction.Measurements
variable {F : ℕ → System} (m : Measurements F)
local notation "C" => m.reduction.chart
local notation "R" => WeightedReachability.read C
local notation "S" => m.reduction.states
local notation "O" => observed m.D 2
local notation "E" => EuclideanSpace ℝ (Fin (Module.finrank ℝ m.Space))

/-- Every linear test gives an affine function on the measured span. -/
theorem test_function (e : Module.Dual ℝ (F 2).Space) :
    ∃ f : m.Space →ᵃ[ℝ] ℝ, ∀ x ∈ (O).states, f (R x) = e x := by
  let L := bitEquiv C m.reduction.shape.2
  obtain ⟨f,eq⟩ := (weightedRule.trans L.dualMap).surjective e
  change homog C f = e at eq
  refine ⟨f, fun x hx => ?_⟩
  rw [← eq]
  exact (homog_unit C f (Prod.ext (m.calibrated x hx) rfl)).symm

/-- Pull a ball chart back to the original states, including its
extreme points, distinguishing effects and measured probabilities. -/
theorem represents (a6 : BitCompleteness O) (K : m.Space ≃ᵃ[ℝ] E)
    (ball : K '' S = closedBall 0 1)
    (prob : ∀ f : m.Space →ᵃ[ℝ] ℝ, (∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1) →
      ∀ n ∈ S, ∀ s ∈ S, f n = 1 → f s = 0 → ∀ x, f x = (1 + ⟪K n, K x⟫) / 2) :
    BitBall.Represents O (K.toAffineMap.comp (R).toAffineMap) := by
  obtain ⟨bijection,pure⟩ := m.original_states
  have pull (e) (he : e ∈ (O).effects) : ∃ f : m.Space →ᵃ[ℝ] ℝ,
      (∀ u ∈ S, 0 ≤ f u ∧ f u ≤ 1) ∧ ∀ x ∈ (O).states, f (R x) = e x := by
    obtain ⟨f,hf⟩ := m.test_function e
    refine ⟨f,fun u hu => ?_,hf⟩
    obtain ⟨x,hx,rfl⟩ := bijection.surjOn hu
    rw [hf x hx]
    exact (O).valid e he hx
  constructor
  · exact (show BijOn K S (closedBall 0 1) by
      rw [← ball]
      exact K.injective.injOn.bijOn_image).comp bijection
  · let _ := m.span_nontrivial
    let _ : Nontrivial E := K.injective.nontrivial
    change (fun x => K (R x)) '' (O).states.extremePoints ℝ = _
    rw [← image_image,pure,BitBall.pure_image,ball,StrictConvexSpace.extremePoints_closedBall_eq_sphere]
  · intro x hx y hy
    have mem := (image_eq_closedBall_iff K S).mp ball
    refine Iff.trans ?_ (Ball.distinguishable_iff (K (R x)) (K (R y))
      ((mem _).mp (bijection.mapsTo hx)) ((mem _).mp (bijection.mapsTo hy)))
    constructor
    · rintro ⟨e,he,yes,no⟩
      obtain ⟨f,hf,eq⟩ := pull e he
      obtain ⟨a,w,valid,h⟩ := measurement_in_chart K S ball f hf
      exact ⟨a,w,valid,(h _).symm.trans ((eq x hx).trans yes),
        (h _).symm.trans ((eq y hy).trans no)⟩
    · rintro ⟨a,w,valid,yes,no⟩
      obtain ⟨f,hf,eq⟩ := measurement_of_chart K S ball a w valid
      have read (z) (hz : z ∈ (O).states) : homog C f z = f (R z) :=
        homog_unit C f (Prod.ext (m.calibrated z hz) rfl)
      obtain ⟨g,hg,zero,one⟩ := a6.distinguish (valid_rule m.T m.L C m.D m.calibrated f hf)
        hy hx ((read y hy).trans ((eq _).trans no)) ((read x hx).trans ((eq _).trans yes))
      exact ⟨g,hg,one,zero⟩
  · intro e he x hx y hy yes no z hz
    obtain ⟨f,hf,eq⟩ := pull e he
    exact (eq z hz).symm.trans (prob f hf _ (bijection.mapsTo hx) _ (bijection.mapsTo hy)
      ((eq x hx).trans yes) ((eq y hy).trans no) _)
end Reconstruction.Measurements

namespace FiniteData
variable {F : ℕ → System.{0}} (O : Family F) (d : FiniteData F)
  (a1 : WeightedPreparations O d) (a7 : JointPreparations O d)
  (a8 : PortConditioning O d) (a3 : JointFrequencies O d) (a9 : WeightedTomography O d)
  {n : ℕ} (p : Fin n → (O 2).effects)
  (a4 : BitCoordinates (comparison O d a1 a7 a8 a3 a9) p)
  (a5 : A6 (comparison O d a1 a7 a8 a3 a9) p)
local notation "refBit" => reference O d a1 a7 a8 a3 a9 p a4 a5
include p a4 a5

/-- The original bit preparations form a ball. All dimensions here
are measured, with one extra coordinate for the total weight. Neither
pair dynamics nor the dimension and register theorems are inputs. -/
theorem bit_state_ball
    (a10 : ClosedControls.devices (O 2))
    (bitMotion : BitTransport O)
    (a6 : BitCompleteness (O 2)) (omissions : TestExtension.Subspaces O) :
    ∃ (k : ℕ) (K : (F 2).Space →ᵃ[ℝ] EuclideanSpace ℝ (Fin k)),
      (F 2).count = 1 + k ∧ BitBall.Represents (O 2) K := by
  obtain ⟨c,ρ,closed⟩ := ReferenceBit.centered refBit (same O d a1 a7 a8 a3 a9) a10
  let m : Measurements F := ⟨refBit,c⟩
  have original : observed m.D = O := same O d a1 a7 a8 a3 a9
  have mix : A1 (observed m.D 2) := by rw [original]; exact mixture O d 2 a1
  have complete : BitCompleteness (observed m.D 2) := by rw [original]; exact a6
  obtain ⟨T,ball,prob⟩ := m.ball_probabilities ρ closed
    (bitMotion m ρ original closed) mix complete (by rw [original]; exact omissions)
  refine ⟨Module.finrank ℝ m.Space,
    T.toAffineMap.comp (WeightedReachability.read m.reduction.chart).toAffineMap,?_,?_⟩
  · rw [System.count,(bitEquiv m.reduction.chart m.reduction.shape.2).finrank_eq,
      Module.finrank_prod,Module.finrank_self]
  · rw [← original]
    exact m.represents complete T ball prob

/-- Every unit direction has a physical pole test. The same chart
predicts all its readings, including on mixed preparations. -/
theorem pole_tests
    (a10 : ClosedControls.devices (O 2))
    (bitMotion : BitTransport O)
    (a6 : BitCompleteness (O 2)) (omissions : TestExtension.Subspaces O) :
    ∃ (k : ℕ) (K : (F 2).Space →ᵃ[ℝ] EuclideanSpace ℝ (Fin k)),
      BitBall.Represents (O 2) K ∧ ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 →
        ∃ e ∈ (O 2).effects, ∀ z ∈ (O 2).states, e z = (1 + ⟪u, K z⟫) / 2 := by
  obtain ⟨k,K,_,h⟩ := bit_state_ball O d a1 a7 a8 a3 a9 p a4 a5
    a10 bitMotion a6 omissions
  refine ⟨k,K,h,?_⟩
  intro u hu
  obtain ⟨x,hx,px⟩ := h.states.surjOn (show u ∈ closedBall 0 1 by
    simp [mem_closedBall, hu])
  obtain ⟨y,hy,py⟩ := h.states.surjOn (show -u ∈ closedBall 0 1 by
    simp [mem_closedBall, hu])
  obtain ⟨e,he,one,zero⟩ := (h.opposite x hx y hy).mpr (by rw [px]; exact ⟨py,hu⟩)
  refine ⟨e,he,?_⟩
  rw [← px]
  exact h.probability e he x hx y hy one zero
end FiniteData
end
end Theory
