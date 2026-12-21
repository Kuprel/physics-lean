import checks.CheckGapPhaseLaw
import math.LaplaceClosure

/-!
# Point readings of a Hermitian insertion in every vacuum sector

For each character, shrink a real test function at a fixed point.
Positivity of the energy measure passes to the limit.
-/
namespace WilsonPublicCheck.Charge
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open Stress
variable (U : Insertion T) (P : Phases T) (i : T.Character)

def wave (r : ℝ) (x : Points 2) :=
  (P.source i).wave 2 (complexShift r (stepTime 1) x) (spatialPoints x) U.labels

abbrev surface := (P.source i).surface 2 U.labels

theorem regular (h : T.Reconstructed) :
    TemperedRay.Law (wave U P i) (velocities (stepTime 1)) (surface U P i) := by
  obtain ⟨v,e⟩ := h.represents (⟨4,U.val⟩ : T.Tag)
  have eq : U.labels = Sparse.fields T (fun _ : Fin 2 => v) := by
    funext j
    exact (congrArg (fun z : T.Tag => T.toLabel z.1 z.2) e).symm
  unfold wave surface
  rw [eq]
  exact Sparse.ray_law P i _ _ Trace.steps

theorem boundary (f : YangMills.TestFunction) (q : JointTest 2)
    (e : ∀ x, q x = tensorTest (Trace.tests f) x) (t : ℝ) :
    surface U P i (SchwartzMoves.move (t • velocities (stepTime 1)) q) =
      charFun (law U P i f) t := by
  obtain ⟨l,b,a⟩ := (P.source i).tensor _ U.labels (shiftedTests 1 t (Trace.tests f))
  have g : SchwartzMoves.move (t • velocities (stepTime 1)) q = l :=
    SchwartzMap.ext fun x => (move_tensor _ _ e _ _ x).trans (b x).symm
  rw [g,surface,a,← phase_shift]

theorem finite (f : YangMills.TestFunction) : IsFiniteMeasure (law U P i f) := by
  unfold law marginal
  infer_instance

theorem recovered (h : T.Reconstructed) (f : YangMills.TestFunction)
    {r : ℝ} (p : 0 < r) :
    (∫ x, wave U P i r x * tensorTest (Trace.tests f) x) =
      (TraceHeat.value (law U P i f) r : ℂ) := by
  let := finite U P i f
  obtain ⟨q,e,_⟩ := (P.source i).tensor _ U.labels (Trace.tests f)
  have a := regular U P i h
  have b : ∀ᵐ t ∂law U P i f, 0 ≤ t := nonnegative (P.source i).axioms _
  have v := TraceHeat.recover b (a.tested q)
    (fun z hz => by
      have j := a.boundary q z hz
      rw [boundary U P i f q e] at j
      exact j) p
  simpa only [TemperedRay.pair,zero_smul,add_zero,e] using v

def kernel (r : ℝ) := Trace.realKernel (wave U P i r)

theorem bounded (h : T.Reconstructed) {r : ℝ} (p : 0 < r) :
    TraceHeat.Bounded (kernel U P i r) := by
  have a := regular U P i h
  obtain ⟨A,e⟩ := a.strip _ p
  exact Trace.real_bounded (a.regular _ p) ⟨A,e _ le_rfl⟩

theorem positive_test (h : T.Reconstructed) (f : 𝓢(Spacetime,ℝ)) :
    LaplaceTests.Positive (TraceHeat.reading (kernel U P i) f) := by
  let := finite U P i (Trace.complexify f)
  have q : ∀ᵐ t ∂law U P i (Trace.complexify f), 0 ≤ t :=
    nonnegative (P.source i).axioms _
  apply LaplaceTests.Represents.positive (μ:=law U P i (Trace.complexify f))
  refine ⟨q,fun _ p => TraceHeat.finite q p.le,fun r p => ?_⟩
  have a := regular U P i h
  obtain ⟨A,e⟩ := a.strip _ p
  rw [TraceHeat.reading,kernel,Trace.real_pair (a.regular _ p) ⟨A,e _ le_rfl⟩,
    Trace.test_eq,recovered U P i h _ p,Complex.ofReal_re]
  rfl

theorem positive_point (h : T.Reconstructed) (x : Spacetime) :
    LaplaceTests.Positive (fun r => kernel U P i r (x,x)) :=
  LaplaceTests.limit (l:=atTop)
    (Eventually.of_forall fun n => positive_test U P i h (TraceHeat.probe x n))
    (fun _ p => TraceHeat.sharp (bounded U P i h p) x x)

end
end WilsonPublicCheck.Charge

#print axioms WilsonPublicCheck.Charge.wave
#print axioms WilsonPublicCheck.Charge.surface
#print axioms WilsonPublicCheck.Charge.regular
#print axioms WilsonPublicCheck.Charge.boundary
#print axioms WilsonPublicCheck.Charge.finite
#print axioms WilsonPublicCheck.Charge.recovered
#print axioms WilsonPublicCheck.Charge.kernel
#print axioms WilsonPublicCheck.Charge.bounded
#print axioms WilsonPublicCheck.Charge.positive_test
#print axioms WilsonPublicCheck.Charge.positive_point
