import math.LaboratoryCalibration
import physics.BitTestLimits
import physics.ObservableControls
import physics.WeightedReachability

namespace Theory.LaboratoryCalibration
noncomputable section
open Set Filter Topology Axioms ModelOperations StateCount Apart
  BitTestLimits WeightedReachability

section Tests
variable {W : Type*} [AddCommGroup W] [Module ℝ W] (O : Operations W)

/-- When settings are a finite menu of probes preceded by physical
controls, ClosedControls supplies compactness in the observable presentation. -/
theorem controlled {V G I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Group G] [Fintype I] (ρ : G →* (V →L[ℝ] V))
    {K : Set V} (stable : ∀ g, ρ g '' K = K) (geometry : Symmetries.FiniteShape K)
    (a10 : ClosedControls ρ) (spans : Submodule.span ℝ O.states = ⊤)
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

section Dynamics
variable {A : StateCount.System} {ι : Type*} (O : Operations A.Space)
  (C : A.Space →ₗ[ℝ] Matrix ι ι ℂ)
local notation "M" => Matrix ι ι ℂ

/-- Realizing the generators suffices for arbitrarily long circuits.
Composition is built into the submonoid of laboratory changes.
A2 gives the actual test after the circuit for every available readout. -/
theorem dynamics (w : Weight A) (base_eq : O.states = base w)
    (faith : InjOn C O.states) (a2 : A2 O) (gates : Set (Function.End M))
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
    refine ⟨d ∘ₗ g,a2 g hg d hd,fun x hx => ?_⟩
    rw [act _ hx,he _ (moves O hg hx)]
    rfl
end Dynamics
end
end Theory.LaboratoryCalibration
