import FromAxioms.MeasurableClock
import FromAxioms.FiniteLaboratories
import FromAxioms.PhysicalSources
import FromAxioms.PartOnePremises

/-!
# The stationary time law for an isolated finite laboratory

A clock specifies the reversible state of evolution D t relative to a
common reference. No regularity of D or choice of D 0 is built into
the data. Intervals compare the same history at two clock readings.
-/
namespace FromAxioms
noncomputable section
open Set StateCount ModelOperations QuantumTheory PartOnePremises

namespace Clock
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {O : Operations V}
  (D : ℝ → O.changesˣ)

/-- The unique reversible change carrying D a to D b. -/
def interval (a b : ℝ) : O.changesˣ := D b * (D a)⁻¹

theorem carries (a b : ℝ) : interval D a b * D a = D b := by
  simp [interval]

theorem unique (a b : ℝ) (g : O.changesˣ) : g * D a = D b ↔ g = interval D a b :=
  ⟨fun h => mul_right_cancel (h.trans (carries D a b).symm),
    fun h => h.symm ▸ carries D a b⟩

theorem compose (a b c : ℝ) : interval D b c * interval D a b = interval D a c := by
  apply (unique D a c _).mp
  rw [mul_assoc, carries, carries]

/-- Compare a fixed preparation and test after shifting both endpoints. -/
def readings (offset : ℝ) (times : ℝ × ℝ) (outcome : O.states × O.effects) : ℝ :=
  outcome.2.val (operator O (interval D (times.1 + offset) (times.2 + offset)) outcome.1.val)

end Clock

open Clock

namespace SourceNode
/-- The finite clock clause of A19. The same experiment is compared in
different clock origins. Only its probabilities from a fixed origin
must be Borel measurable. No continuity or generator is assumed. -/
def A19.finiteClock {V : Type*} [AddCommGroup V] [Module ℝ V] (O : Operations V)
    (D : ℝ → O.changesˣ) : Prop :=
  A19 (readings D) ∧
    ∀ x ∈ O.states, ∀ e ∈ O.effects, Measurable fun t => e (operator O (interval D 0 t) x)
end SourceNode

namespace FiniteData
open SourceNode
variable {F : ℕ → System.{0}} (O : Family F) (d : FiniteData F) {N : ℕ}
  (a1 : A1.weighted O d) (a9 : A9.weighted O d) (D : ℝ → (O N).changesˣ)

include a1 a9 in
/-- Clock independence of all probabilities is equality of changes
on the entire span, including on unnormalized preparations. -/
theorem clock_shift (a19 : A19.finiteClock (O N) D) : TimeShift (interval D) := by
  intro a b h
  apply Units.ext
  apply Subtype.ext
  have base : (O N).states = Apart.base (weight O d a1 N) := (a1 N).2.1
  apply LinearMap.ext_on (show Submodule.span ℝ (O N).states = ⊤ by
    rw [base, WeightedReachability.base_spans])
  intro x hx
  have onCone (g : (O N).changesˣ) : operator (O N) g x ∈ (F N).cone := by
    have h := moves (O N) (allowed _ g) hx
    rw [base] at h
    exact h.1
  refine a9.1 N _ (onCone (interval D (a + h) (b + h))) _ (onCone (interval D a b)) ?_
  intro e he
  simpa only [readings, add_zero] using! a19.1 h 0 (a,b) (⟨x,hx⟩,⟨e,he⟩)

/-- One continuous probability law in elapsed time, derived without
a matrix representation or the full quantum reconstruction. -/
theorem finite_clock_law (a1 : A1.weighted O d) (a9 : A9.weighted O d)
    (D : ℝ → (O N).changesˣ) (a19 : A19.finiteClock (O N) D) :
    TimeShift (interval D) ∧ interval D 0 0 = 1 ∧
    (∀ s t, interval D 0 (s + t) = interval D 0 s * interval D 0 t) ∧
    ∀ x ∈ (O N).states, ∀ e ∈ (O N).effects,
      Continuous fun t => e (operator (O N) (interval D 0 t) x) := by
  have shift := clock_shift O d a1 a9 D a19
  have law := group_law_of_TimeShift _ (compose D) shift
  refine ⟨shift,by simp [interval],law,?_⟩
  intro x hx e he
  let w := weight O d a1 N
  have basis (i) : Laboratory.preparationBasis w i ∈ (O N).states := by
    rw [show (O N).states = Apart.base w from (a1 N).2.1]
    exact Laboratory.preparationBasis_mem w i
  exact continuous_readings (O N) _ basis (Apart.span_tests _ (a9.1 N)) _ law x (a19.2 x hx) he

end FiniteData
end
end FromAxioms
