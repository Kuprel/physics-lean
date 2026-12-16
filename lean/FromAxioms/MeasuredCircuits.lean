import FromAxioms.SourceReconstruction

/-!
# Running unitary circuits on the reconstructed family

H030–H032 for arbitrary lists of unitary gates, including the empty
circuit. The implementation is unique as an operation on the state
span. No claim of uniqueness of device names or unitary phases is made.
-/
namespace FromAxioms.MeasuredCircuits
noncomputable section
open Set Matrix StateCount ModelOperations QuantumTheory Reconstruction
open StateAutomorphisms StateEffects KadisonWigner SourceNode
open scoped ComplexOrder

variable {S : StateCount.System} {N : ℕ} {O : Operations S.Space}
local notation "M" => Matrix (Fin N) (Fin N) ℂ
variable {C : S.Space →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ}

/-- A valid linear test is available at any identified size, including
sizes where the construction did not use a sequential-test premise. -/
theorem tests (w : Apart.Weight S) (base : O.states = Apart.base w)
    (h : Identifies O C) (f : Module.Dual ℝ S.Space) (hf : MapsTo f O.states (Icc 0 1)) :
    f ∈ O.effects := by
  have inj := MeasurementMixtures.faithful w (D := C) (base ▸ h.states)
  let T := (f ∘ₗ C.leftInverse).toAffineMap
  have inv (x) : T (C x) = f x := by
    change f (C.leftInverse (C x)) = f x
    rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj)]
  obtain ⟨e,he,eq⟩ := affine_effect T (by
    intro X hX
    obtain ⟨x,hx,rfl⟩ := h.states.surjOn hX
    rw [inv]
    exact hf hx)
  obtain ⟨g,hg,read⟩ := h.test _ he
  have same : f = g := by
    apply LinearMap.ext_on (show Submodule.span ℝ O.states = ⊤ by
      rw [base,WeightedReachability.base_spans])
    intro x hx
    exact (inv x).symm.trans ((eq (h.states.mapsTo hx)).trans (read x hx).symm)
  exact same.symm ▸ hg

theorem sequential (w : Apart.Weight S) (base : O.states = Apart.base w)
    (h : Identifies O C) : A3 O :=
  fun _ hg _ he => tests w base h _ fun _ hx => O.valid _ he (moves O hg hx)

variable {ι : Type*} (U : ι → Matrix (Fin N) (Fin N) ℂ)

def gate (i : ι) : Function.End M := ⇑(conjN (U i))

/-- Matrix products act on the input from right to left. -/
def circuit (word : List ι) : Function.End M := (word.map (gate U)).prod

theorem generators (h : Identifies O C) (unit : ∀ i, (U i)ᴴ * U i = 1) :
    ∀ f ∈ range (gate U), f ∈ changes O C := by
  rintro _ ⟨i,rfl⟩
  obtain ⟨g,hg,act⟩ := h.gate _ (unit i)
  exact ⟨g,hg,fun x hx => (act x hx).symm⟩

theorem generated (word : List ι) : circuit U word ∈ Submonoid.closure (range (gate U)) := by
  apply Submonoid.list_prod_mem
  intro f hf
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
  exact Submonoid.subset_closure (mem_range_self _)

variable {F : ℕ → System} {I G H : Type*} [Group G] [Group H] (E : Experiments F I G H)

local notation "R" => observed E.m.D N

/-- One identification at each positive size implements every finite
word and every following test in the original laboratory. -/
theorem run (hn : 1 ≤ N) :
    ∃ C : (F N).Space →ₗ[ℝ] M, Identifies R C ∧ Function.Injective C ∧ A3 R ∧
      ∀ (U : ι → M), (∀ i, (U i)ᴴ * U i = 1) → ∀ word : List ι,
      (∃! g : Module.End ℝ (F N).Space, g ∈ (R).changes ∧
        ∀ x ∈ (R).states, circuit U word (C x) = C (g x)) ∧
      ∀ e ∈ effects R C, ∃ d ∈ (R).effects, ∀ x ∈ (R).states,
        d x = e (circuit U word (C x)) := by
  obtain ⟨C,h⟩ := (Reconstruction.quantum_theory E).2 N hn
  let w := (E.m.L.tests N).weight
  have inj := MeasurementMixtures.faithful w (D := C) h.states
  have a3 := sequential w rfl h
  exact ⟨C,h,inj,a3,fun U unit word => LaboratoryCalibration.dynamics R C w rfl
    inj.injOn a3 _ (generators U h unit) _ (generated U word)⟩

end
end FromAxioms.MeasuredCircuits
