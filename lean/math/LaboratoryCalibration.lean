import math.BitTestLimits
import math.ObservableControls
import math.WeightedReachability

/-!
# Test limits, choice of unit and laboratory dynamics

Use the measured probabilities on the normalized base as the topology
for test families. Its points determine linear tests on the state span.
-/
namespace Theory.LaboratoryCalibration
noncomputable section
open Set Filter Topology ModelOperations StateCount Apart
  BitTestLimits WeightedReachability

section Tests
variable {W : Type*} [AddCommGroup W] [Module ℝ W] (O : Operations W)

def readings (f : Module.Dual ℝ W) : O.states → ℝ := fun x => f x

theorem closed_tests (spans : Submodule.span ℝ O.states = ⊤)
    (compact : IsCompact (readings O '' O.effects)) : ClosedTests O := by
  intro e f _ hf lim
  have conv : Tendsto (fun n => readings O (f n)) atTop (𝓝 (readings O e)) :=
    tendsto_pi_nhds.mpr fun x => lim.tendsto_at x.property
  obtain ⟨g,hg,eq⟩ := compact.isClosed.mem_of_tendsto conv
    (Eventually.of_forall fun n => mem_image_of_mem _ (hf n))
  have same : g = e := LinearMap.ext_on spans fun x hx => congrFun eq ⟨x,hx⟩
  exact same ▸ hg

/-- A compact set of continuously adjustable test settings suffices.
It is enough to have continuity separately for each preparation. -/
theorem settings {I : Type*} [TopologicalSpace I] [CompactSpace I]
    (spans : Submodule.span ℝ O.states = ⊤) (d : I → Module.Dual ℝ W)
    (all : O.effects = range d) (cont : ∀ x ∈ O.states, Continuous fun i => d i x) :
    ClosedTests O := by
  apply closed_tests O spans
  rw [all,← range_comp]
  exact isCompact_range (continuous_pi fun x => cont x x.property)
end Tests

section Unit
variable {A : StateCount.System} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} (C : WeightedChart A K) (u : Weight A)

theorem calibration_iff :
    (∀ x ∈ base u, (C.coords x).1 = 1) ↔ (weight C).total = u.total := by
  constructor
  · intro h
    exact LinearMap.ext_on (base_spans u) fun x hx => (h _ hx).trans hx.2.symm
  · intro h x hx
    change (weight C).total x = 1
    rw [h,hx.2]

def twice : Weight A where
  total := (2:ℝ) • u.total
  pos x hx hn := mul_pos (by norm_num : (0:ℝ) < 2) (u.pos x hx hn)

theorem units_differ (hne : K.Nonempty) :
    (∀ x ∈ base (weight C), (C.coords x).1 = 1) ∧
    ¬ (∀ x ∈ base (twice (weight C)), (C.coords x).1 = 1) := by
  refine ⟨fun _ hx => hx.2,fun h => ?_⟩
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy,_⟩ := (normalized C).symm.subset hx
  have eq := LinearMap.congr_fun ((calibration_iff C _).mp h) y
  change (weight C).total y = 2 * (weight C).total y at eq
  rw [hy.2] at eq
  norm_num at eq
end Unit
end
end Theory.LaboratoryCalibration
