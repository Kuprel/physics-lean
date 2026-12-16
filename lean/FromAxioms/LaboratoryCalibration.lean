import FromAxioms.BitTestLimits
import FromAxioms.ObservableControls
import FromAxioms.WeightedReachability

/-!
# Test limits, choice of unit and laboratory dynamics

Use the measured probabilities on the normalized base as the topology
for test families. Its points determine linear tests on the state span.
-/
namespace FromAxioms.LaboratoryCalibration
noncomputable section
open Set Filter Topology SourceNode ModelOperations StateCount Apart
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

/-- When settings are a finite menu of probes preceded by physical
controls, A10 supplies compactness in the observable presentation. -/
theorem controlled {V G I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Group G] [Fintype I] (ρ : G →* (V →L[ℝ] V))
    {K : Set V} (stable : ∀ g, ρ g '' K = K) (geometry : Symmetries.FiniteShape K)
    (a10 : A10 ρ) (spans : Submodule.span ℝ O.states = ⊤)
    (d : I → range ρ → Module.Dual ℝ W)
    (all : O.effects = range (Function.uncurry d))
    (cont : ∀ i x, x ∈ O.states → Continuous fun u => d i u x) : ClosedTests O := by
  let _ : CompactSpace (ObservableControls.realized ρ stable) :=
    ObservableControls.compact ρ stable geometry a10
  let _ : CompactSpace (range ρ) := (ObservableControls.identification ρ stable).symm.compactSpace
  apply closed_tests O spans
  have eq : readings O '' O.effects = ⋃ i, range (fun u => readings O (d i u)) := by
    rw [all,← range_comp]
    ext f
    simp only [mem_range,mem_iUnion,Prod.exists,Function.comp_apply,Function.uncurry_apply_pair]
  rw [eq]
  exact isCompact_iUnion fun i => isCompact_range (continuous_pi fun x => cont i x x.property)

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

section Dynamics
variable {A : StateCount.System} {ι : Type*} (O : Operations A.Space)
  (C : A.Space →ₗ[ℝ] Matrix ι ι ℂ)
local notation "M" => Matrix ι ι ℂ

/-- Realizing the generators suffices for arbitrarily long circuits.
Composition is built into the submonoid of laboratory changes (A2).
A3 gives the actual test after the circuit for every available readout. -/
theorem dynamics (w : Weight A) (base_eq : O.states = base w)
    (faith : InjOn C O.states) (a3 : A3 O) (gates : Set (Function.End M))
    (lab : ∀ f ∈ gates, f ∈ changes O C)
    (f : Function.End M) (hf : f ∈ Submonoid.closure gates) :
    (∃! g : Module.End ℝ A.Space, g ∈ O.changes ∧
      ∀ x ∈ O.states, f (C x) = C (g x)) ∧
    ∀ e ∈ effects O C, ∃ d ∈ O.effects, ∀ x ∈ O.states, d x = e (f (C x)) := by
  have physical : f ∈ changes O C := by
    induction hf using Submonoid.closure_induction with
    | mem g hg => exact lab g hg
    | one => exact ⟨1,O.changes.one_mem,fun _ _ => rfl⟩
    | mul u v _ _ hu hv =>
      obtain ⟨a,ha,ea⟩ := hu
      obtain ⟨b,hb,eb⟩ := hv
      refine ⟨a * b,O.changes.mul_mem ha hb,fun x hx => ?_⟩
      change u (v (C x)) = C (a (b x))
      rw [eb x hx,ea _ (moves O hb hx)]
  obtain ⟨g,hg,act⟩ := physical
  constructor
  · refine ⟨g,⟨hg,act⟩,?_⟩
    rintro h ⟨hh,eq⟩
    apply LinearMap.ext_on (show Submodule.span ℝ O.states = ⊤ by rw [base_eq,base_spans])
    intro x hx
    exact faith (moves O hh hx) (moves O hg hx) ((eq x hx).symm.trans (act x hx))
  · rintro e ⟨d,hd,he⟩
    refine ⟨d ∘ₗ g,a3 g hg d hd,fun x hx => ?_⟩
    rw [act _ hx,he _ (moves O hg hx)]
    rfl

end Dynamics
end
end FromAxioms.LaboratoryCalibration
