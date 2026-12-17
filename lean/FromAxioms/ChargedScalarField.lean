import FromAxioms.ScalarComplex
import FromAxioms.TimeExcitation
import FromAxioms.TimeClustering
import FromAxioms.PlaneMomentum
import FromAxioms.TimeAllEuclidean
import FromAxioms.SignalBoundary
import FromAxioms.SchwingerLocal

/-!
# The massive interacting scalar field in two spacetime dimensions

The coupling interval is independent of both cutoffs. The same family
of analytic moments gives the Euclidean lattice limits and the real
vacuum distributions. The common field domain is cyclic, covariant
and local. The fourth cumulant is nonzero on real compactly supported
tests, and the joint translation spectrum has a mass gap.
-/
namespace FromAxioms.ChargedScalarField
open Filter Topology MeasureTheory
open WightmanDomain (Ω domain Motion)
open TimeRealization (Space)
open TimeExcitation (φ)
open ScalarTransfer (Model)
open ScalarAxioms (moment)
open SmearFourth (Weak)
open BulkDistribution (Test)
open SectionDecay (Tests Profiles Times q)
open SharpAnalytic (tube)
open TimeGaps (Points positions)
open FiniteTube (axis)
open TimeEuclidean (Ordered onAxis)
open TimeAllEuclidean (evaluate)
open scoped InnerProductSpace
noncomputable section
variable {t : ℝ} {ht : Weak t} (A : Model ht) (M : Space A) (D : Motion M PlanePoincare)

theorem axioms (h : 2*t ≤ UniformClustering.radius) :
    ScalarAxioms.Field (Ω M) (φ A M) D.U where
  separable := TimeSeparable.separable A M
  dense := WightmanDomain.dense M
  unit := TimeRealization.vacuum_norm A M
  strong := TimeCovariance.strong A M D
  vacuum := D.vacuum
  unique _ := TimeSpectrum.invariant A M D
  spectrum x := ⟨PlaneMomentum.law A M D x,inferInstance,PlaneMomentum.mass A M D x,
    PlaneMomentum.support A M D x,PlaneMomentum.characteristic A M D x⟩
  massive a := ⟨TimeGenerators.evolution A M D a,fun _ => rfl,Stone.self_adjoint _,
    TimeGenerators.fixed A M D a,fun _ => TimeGenerators.unique A M D a,
    fun _ _ => TimeGenerators.energy A M D a,TimeSpectrum.massive A M D a⟩
  distribution := TimeRealization.continuous_field A M
  tempered k := by
    simp_rw [TimeExcitation.eval]
    exact TimeWords.continuous A k
  symmetric := WightmanDomain.symmetric_on_domain M
  covariance := TimeRealization.covariance A M D
  local_commutation _ _ := TimeRealization.locality A M h
  cyclic := TimeRealization.cyclic A M
  centered := TimeExcitation.centered A M
  excited := TimeExcitation.excited A M h
  interacting := TimeExcitation.interacting A M h

/-- Both boundary identifications are for the same moments. In the
Euclidean identity the sequence ranges over the fully interacting tori. -/
structure Continuation : Prop where
  stable : ∀ n (w : QuarticLattice.Site n → ℝ) (hw : WindowGeometry.Region w),
    StableTilt.Stable (QuarticLattice.law n 1) (ShellEstimates.V hw.pos)
  analytic : ∀ k (g : Profiles k), DifferentiableOn ℂ
    (fun z => SharpAnalytic.M A z g) (tube k)
  sharp : ∀ k (s : Times k) (F : Tests k), axis s ∈ tube k →
    SharpAnalytic.M A (axis s) (q s F) =
      ↑(BulkState.state ht (∏ i, SliceSections.insert ht (F i) (s i)))
  euclidean : ∀ k (F : Tests k), (∀ i, SliceIntegral.CompactTime (F i)) → Ordered F →
    Integrable (onAxis (SharpAnalytic.M A) F) volume ∧
    Tendsto (fun n => (SchwingerGrowth.sample t n (SchwingerGrowth.tensor (fun i => F i)) : ℂ))
      atTop (𝓝 (∫ s, onAxis (SharpAnalytic.M A) F s))
  exhaustions : ∀ k (F : Tests k), (∀ i, SliceIntegral.CompactTime (F i)) → Ordered F →
    ∀ (w : ∀ n, QuarticLattice.Site n → ℝ) (hw : ∀ n, WindowGeometry.Region (w n)),
      BulkRotation.Exhaust w → ∀ R : GreenLimit.Rotation,
        Tendsto (fun n => (RegionProducts.moment (hw n) t Finset.univ
          (fun i => FreeKernel.pull R (F i)) : ℂ)) atTop
          (𝓝 (∫ s, onAxis (SharpAnalytic.M A) F s))
  /-- Sorting the time coordinates removes both the support and ordering restrictions. -/
  unrestricted : ∀ k (F : Tests k),
    Integrable (evaluate (SharpAnalytic.M A) F) volume ∧
    (∫ s, evaluate (SharpAnalytic.M A) F s) =
      ↑(BulkState.state ht (∏ i, BulkDistribution.Φ ht (F i))) ∧
    Tendsto (fun n => (SchwingerGrowth.sample t n (SchwingerGrowth.tensor (fun i => F i)) : ℂ))
      atTop (𝓝 (∫ s, evaluate (SharpAnalytic.M A) F s)) ∧
    ∀ (w : ∀ n, QuarticLattice.Site n → ℝ) (hw : ∀ n, WindowGeometry.Region (w n)),
      BulkRotation.Exhaust w → ∀ R : GreenLimit.Rotation,
        Tendsto (fun n => (RegionProducts.moment (hw n) t Finset.univ
          (fun i => FreeKernel.pull R (F i)) : ℂ)) atTop
          (𝓝 (∫ s, evaluate (SharpAnalytic.M A) F s))
  real_time : ∀ k (F : Tests k),
    Tendsto (fun y => ∫ s, SharpAnalytic.M A (positions s y) (q s F)) (𝓝[>] (0:ℝ))
      (𝓝 (moment (Ω M) (φ A M) (List.ofFn F)))

  windows : ∀ (b : SchwingerWindows.Window) (x : SchwingerMoving.Space),
    Set.EqOn (SignalCompatibility.W A b x)
      (SchwingerParameters.tube ht (SchwingerMultitime.setup b) (SchwingerMultitime.shifted b x))
      (HeatWords.domain (Fin 3))
  joint_boundary : ∀ (b : SchwingerWindows.Window) (f : SchwingerMoving.Test),
    Tendsto (fun y => ∫ x : SchwingerMoving.Space, ∫ u : SchwingerProfiles.Gaps,
      f (x,u) * SignalCompatibility.W A b x (FiniteEdge.point y u))
      (𝓝[>] 0) (𝓝 (SchwingerMultitime.spacetime ht b f))

theorem continuation (h : 2*t ≤ UniformClustering.radius) : Continuation A M where
  stable _ _ hw := ShellEstimates.stable hw.pos
  analytic _ g _ p := (SharpAnalytic.diff A p g).differentiableWithinAt
  sharp _ _ F p := SharpEuclidean.product_test A p F
  euclidean _ _ c p := ⟨(TimeEuclidean.integral A c p).1,TimeEuclidean.lattice A h c p⟩
  exhaustions _ _ c p _ hw e R := TimeEuclidean.growing A h c p hw e R
  unrestricted _ F := ⟨(TimeAllEuclidean.integral A F).1,(TimeAllEuclidean.integral A F).2,
    TimeAllEuclidean.lattice A h F,fun _ hw e R => TimeAllEuclidean.growing A h F hw e R⟩
  real_time _ F := by
    rw [TimeExcitation.eval]
    exact TimeEuclidean.boundary A F
  windows := SignalBoundary.equality A
  joint_boundary := SignalBoundary.boundary A

/-- The Euclidean and physical constructions have the same cyclic
space and the same time-translation generator, including its domain. -/
def Equivalent (h : Weak t) (hs : 2*t ≤ UniformClustering.radius)
    (N : Space (ScalarTransfer.build h)) (U : Motion N PlanePoincare) : Prop :=
  ∃ J : N.F ≃ₗᵢ[ℂ] SchwingerSpace.space h hs,
    J (Ω N).val = SchwingerSpace.Ω h hs ∧
    (∀ s x, J ((TimeGenerators.evolution (ScalarTransfer.build h) N U 0).U s x) =
      (SchwingerClock.time h hs).U s (J x)) ∧
    (∀ a x, J (U.U (PlanePoincare.translate a) x) = SchwingerSpatial.translate h hs a (J x)) ∧
    ∀ x y, (x,y) ∈ (TimeGenerators.H (ScalarTransfer.build h) N U 0).graph ↔
      (J x,J y) ∈ (SchwingerSpace.H h hs).graph

/-- A uniform interval of strictly positive quartic couplings yielding
a cutoff-free, massive, non-Gaussian local Hermitian scalar field. -/
theorem construction : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioc 0 ε, ∃ h : Weak t,
    ∃ hs : 2*t ≤ UniformClustering.radius,
      SchwingerAxioms.Euclidean h (SchwingerFunctions.distribution h hs) ∧
      SchwingerReconstruction.Dynamics h hs ∧ SchwingerLocal.Probes h ∧
      let B := ScalarTransfer.build h
      ∃ N : Space B, ∃ U : Motion N PlanePoincare,
        ScalarAxioms.Field (Ω N) (φ B N) U.U ∧ ScalarAxioms.Clustering (Ω N) U.U ∧
          Continuation B N ∧ Equivalent h hs N U := by
  obtain ⟨ε,p,e⟩ := SchwingerLocal.construction
  refine ⟨ε,p,fun t q => ?_⟩
  obtain ⟨h,hs,a,d,_,b⟩ := e t q
  let B := ScalarTransfer.build h
  let N : Space B := (TimeWords.moments B).representation
  let U := TimeCovariance.motion B N hs
  exact ⟨h,hs,a,d,b,N,U,axioms B N U hs,TimeClustering.cluster hs N U,
    continuation B N hs,
    TimeIdentification.unitary hs N,TimeIdentification.vacuum hs N,
    TimeIdentification.time hs N U,TimeClustering.translation hs N U,
    TimeIdentification.generator hs N U⟩

end
end FromAxioms.ChargedScalarField
