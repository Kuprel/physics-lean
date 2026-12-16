import FromAxioms.MeasuredBall

/-!
# The state ball and perfect discrimination in the original laboratory

There is a single affine chart for all preparations and tests. The
existence of an available discriminator for antipodal states uses the
attainment part of A12. We do not assume every valid rule is available.
-/
namespace FromAxioms
noncomputable section
open Set Metric StateCount QuantumTheory ModelOperations Reconstruction
open SourceNode PairTables BitChart
open scoped RealInnerProductSpace

namespace BitBall
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (O : Operations V)

/-- An actual test in the catalogue gives yes on x and no on y. -/
def separates (x y : V) : Prop := ∃ e ∈ O.effects, e x = 1 ∧ e y = 0

/-- The chart, including its predictions for the available tests.
Only its restriction to normalized preparations needs to be injective. -/
structure Represents {d : ℕ} (K : V →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) : Prop where
  states : BijOn K O.states (closedBall 0 1)
  pure : K '' O.states.extremePoints ℝ = sphere 0 1
  opposite : ∀ x ∈ O.states, ∀ y ∈ O.states,
    separates O x y ↔ K y = -K x ∧ ‖K x‖ = 1
  probability : ∀ e ∈ O.effects, ∀ x ∈ O.states, ∀ y ∈ O.states, e x = 1 → e y = 0 →
    ∀ z ∈ O.states, e z = (1 + ⟪K x, K z⟫) / 2

theorem Represents.no_three {d : ℕ} {K : V →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)}
    (h : Represents O K) {x y z : V} (hx : x ∈ O.states) (hy : y ∈ O.states)
    (hz : z ∈ O.states) :
    ¬ (separates O x y ∧ separates O x z ∧ separates O y z) := by
  rintro ⟨xy,xz,yz⟩
  have eq : K y = K z :=
    ((h.opposite x hx y hy).mp xy).1.trans ((h.opposite x hx z hz).mp xz).1.symm
  obtain ⟨e,_,one,zero⟩ := yz
  exact one_ne_zero (one.symm.trans ((congrArg e (h.states.injOn hy hz eq)).trans zero))

theorem pure_image {W : Type*} [AddCommGroup W] [Module ℝ W] (T : V ≃ᵃ[ℝ] W) (S : Set V) :
    T '' S.extremePoints ℝ = (T '' S).extremePoints ℝ := by
  ext b
  obtain ⟨a,rfl⟩ := T.surjective b
  have im : ∀ x y, T '' openSegment ℝ x y = openSegment ℝ (T x) (T y) :=
    image_openSegment ℝ T.toAffineMap
  simp only [mem_extremePoints, T.surjective.forall, T.injective.mem_set_image,
    T.injective.eq_iff, ← im]

end BitBall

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
theorem represents (a12 : A12 O) (K : m.Space ≃ᵃ[ℝ] E)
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
      obtain ⟨g,hg,zero,one⟩ := a12.distinguish (valid_rule m.T m.L C m.D m.calibrated f hf)
        hy hx ((read y hy).trans ((eq _).trans no)) ((read x hx).trans ((eq _).trans yes))
      exact ⟨g,hg,one,zero⟩
  · intro e he x hx y hy yes no z hz
    obtain ⟨f,hf,eq⟩ := pull e he
    exact (eq z hz).symm.trans (prob f hf _ (bijection.mapsTo hx) _ (bijection.mapsTo hy)
      ((eq x hx).trans yes) ((eq y hy).trans no) _)

end Reconstruction.Measurements

namespace FiniteData
variable {F : ℕ → System.{0}} (O : Family F) (d : FiniteData F)
  (a1 : A1.weighted O d) (a4 : A4.marginals O d)
  (a5 : A5.ports O d) (a6 : A6.frequencies O d) (a9 : A9.weighted O d)
  {n : ℕ} (p : Fin n → (O 2).effects) (distinct : A7.distinct O)
  (a7 : A7 (comparison O d a1 a4 a5 a6 a9) p)
  (a8 : A8 (comparison O d a1 a4 a5 a6 a9) p)
local notation "refBit" => reference O d a1 a4 a5 a6 a9 p distinct a7 a8

/-- The original bit preparations form a ball. All dimensions here
are measured, with one extra coordinate for the total weight. Neither
pair dynamics nor the dimension and register theorems are inputs. -/
theorem bit_state_ball
    (a10 : A10.centered O refBit)
    (bitMotion : ∀ (m : Measurements.{0} F) (ρ : (O 2).changesˣ →* (m.Space →L[ℝ] m.Space)),
      observed m.D = O → A10.actual m ρ → A11 ρ m.reduction.states (fun _ => ()))
    (a12 : A12 (O 2)) (omissions : TestExtension.Subspaces O) :
    ∃ (k : ℕ) (K : (F 2).Space →ᵃ[ℝ] EuclideanSpace ℝ (Fin k)),
      (F 2).count = 1 + k ∧ BitBall.Represents (O 2) K := by
  obtain ⟨c,ρ,closed⟩ := a10
  let m : Measurements F := ⟨refBit,c⟩
  have original : observed m.D = O := same O d a1 a4 a5 a6 a9
  have mix : A1 (observed m.D 2) := by rw [original]; exact mixture O d 2 a1
  have complete : A12 (observed m.D 2) := by rw [original]; exact a12
  obtain ⟨T,ball,prob⟩ := m.ball_probabilities ρ closed (fun _ => ())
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
    (a10 : A10.centered O refBit)
    (bitMotion : ∀ (m : Measurements.{0} F) (ρ : (O 2).changesˣ →* (m.Space →L[ℝ] m.Space)),
      observed m.D = O → A10.actual m ρ → A11 ρ m.reduction.states (fun _ => ()))
    (a12 : A12 (O 2)) (omissions : TestExtension.Subspaces O) :
    ∃ (k : ℕ) (K : (F 2).Space →ᵃ[ℝ] EuclideanSpace ℝ (Fin k)),
      BitBall.Represents (O 2) K ∧ ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 →
        ∃ e ∈ (O 2).effects, ∀ z ∈ (O 2).states, e z = (1 + ⟪u, K z⟫) / 2 := by
  obtain ⟨k,K,_,h⟩ := bit_state_ball O d a1 a4 a5 a6 a9 p distinct a7 a8
    a10 bitMotion a12 omissions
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
end FromAxioms
