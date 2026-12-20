import math.CyclicFlow
import math.HamiltonianDictionary
import math.CompactDrive

/-!
# From a family of preparation vectors to its closed quantum sector

The two families may live in different ambient Hilbert spaces. A matching
Gram matrix gives a unitary on their generated sectors. Time evolution
is constructed separately from the specified action on preparations.
Every finite choice of transitions can be driven with smooth currents.
-/
namespace Theory.PacketFamily
noncomputable section
set_option autoImplicit false
open Submodule CyclicIsometry InnerProductSpace HamiltonianDictionary
open scoped InnerProductSpace

variable {I H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

abbrev space (f : I → H) := (span ℂ (Set.range f)).topologicalClosure

def state (f : I → H) (i : I) : space f :=
  ⟨f i, (span ℂ (Set.range f)).le_topologicalClosure (subset_span ⟨i,rfl⟩)⟩

theorem total (f : I → H) : Total (state f) := by
  intro x h
  have z : ∀ y ∈ span ℂ (Set.range f), ⟪y,x.val⟫_ℂ = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y e => obtain ⟨i,rfl⟩ := e; exact h i
    | zero => exact inner_zero_left _
    | add _ _ _ _ hu hv => rw [inner_add_left, hu, hv, zero_add]
    | smul c u _ hu => rw [inner_smul_left, hu, mul_zero]
  have c : IsClosed {y : H | ⟪y,x.val⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hz : ⟪x.val,x.val⟫_ℂ = 0 :=
    closure_minimal (fun y hy => z y hy) c x.property
  exact Subtype.ext (inner_self_eq_zero.mp hz)

structure Act (I : Type) where
  change : ℝ → I → I
  zero : ∀ i, change 0 i = i
  add : ∀ t u i, change (t+u) i = change t (change u i)

structure Stationary (α : Act I) (f : I → H) : Prop where
  invariant : ∀ t i j, ⟪f (α.change t i),f (α.change t j)⟫_ℂ = ⟪f i,f j⟫_ℂ
  regular : ∀ i j, Continuous (fun t => ⟪f i,f (α.change t j)⟫_ℂ)

variable [CompleteSpace H] [CompleteSpace K]
  {α : Act I} {f : I → H} {g : I → K}

theorem realization (h : Stationary α f) :
    ∃ U : Stone.Flow (space f), ∀ t i, U.U t (state f i) = state f (α.change t i) :=
  CyclicFlow.implement α.change α.zero α.add (total f) h.invariant h.regular

def flow (h : Stationary α f) := (realization h).choose

theorem flow_state (h : Stationary α f) (t : ℝ) (i : I) :
    (flow h).U t (state f i) = state f (α.change t i) :=
  (realization h).choose_spec t i

theorem unitary (e : ∀ i j, ⟪f i,f j⟫_ℂ = ⟪g i,g j⟫_ℂ) :
    ∃ U : (space f) ≃ₗᵢ[ℂ] (space g), ∀ i, U (state f i) = state g i := by
  obtain ⟨A,h⟩ := extension (state f) (state g) (total f) e
  have onto : Function.Surjective A := by
    change Function.Surjective A.toLinearMap
    apply LinearMap.range_eq_top.mp
    exact full (total g) A.isometry.isClosedEmbedding.isClosed_range (fun i => ⟨state f i,h i⟩)
  exact ⟨LinearIsometryEquiv.ofSurjective A onto, h⟩

variable {U : (space f) ≃ₗᵢ[ℂ] (space g)}

theorem time (h : Stationary α f) (k : Stationary α g)
    (e : ∀ i, U (state f i) = state g i) (t : ℝ) (x : space f) :
    U ((flow h).U t x) = (flow k).U t (U x) := by
  refine determine (total f)
    (A := U.toLinearIsometry.comp ((flow h).U t).toLinearIsometry)
    (B := ((flow k).U t).toLinearIsometry.comp U.toLinearIsometry) ?_ x
  intro i
  change U ((flow h).U t (state f i)) = (flow k).U t (U (state f i))
  rw [flow_state, e, e, flow_state]

theorem generators (h : Stationary α f) (k : Stationary α g)
    (e : ∀ i, U (state f i) = state g i) :
    Conjugates (Stone.generator (flow h)) (Stone.generator (flow k)) U :=
  HamiltonianDictionary.transport (time h k e)

omit [CompleteSpace H] in
def transition (f : I → H) (ij : I × I) : (space f) →L[ℂ] (space f) :=
  rankOne ℂ (state f ij.1) (state f ij.2)

omit [CompleteSpace H] [CompleteSpace K] in
theorem observables (e : ∀ i, U (state f i) = state g i) (ij : I × I) (x : space f) :
    U (transition f ij x) = transition g ij (U x) := by
  rw [transition, transition, rankOne_apply, rankOne_apply, map_smul, ← e, ← e,
    LinearIsometryEquiv.inner_map_map]

/-- Arbitrary finite lists of packet transitions, with a smooth compact
complex time profile for each entry. -/
structure Pulse (I : Type) where
  size : ℕ
  label : Fin size → I × I
  profile : CompactDrive.Source (Fin size)

def amplitude (h : Stationary α f) (vac : I) (J : Pulse I) :=
  CompactDrive.functional (flow h) (transition f ∘ J.label) (state f vac) J.profile

def silent (I : Type) : Pulse I :=
  ⟨0, Fin.elim0, CompactDrive.silent _⟩

theorem normalized (h : Stationary α f) (vac : I) (hv : ‖f vac‖ = 1) :
    amplitude h vac (silent I) = 1 :=
  CompactDrive.normalized _ _ _ hv

theorem sources (h : Stationary α f) (k : Stationary α g)
    (e : ∀ i, U (state f i) = state g i) (vac : I) (J : Pulse I) :
    amplitude h vac J = amplitude k vac J := by
  unfold amplitude
  rw [← e]
  exact CompactDrive.matching _ _ _ (time h k e) (fun i => observables e (J.label i))

theorem duality (h : Stationary α f) (k : Stationary α g)
    (e : ∀ i j, ⟪f i,f j⟫_ℂ = ⟪g i,g j⟫_ℂ) (vac : I) :
    CyclicDictionary.Duality (state f vac) (state g vac)
      (action (flow h)) (action (flow k))
      (fun i => transition f i) (fun i => transition g i)
      (amplitude h vac) (amplitude k vac) := by
  obtain ⟨T,ht⟩ := unitary e
  exact ⟨T, ht vac, time h k ht, observables ht, sources h k ht vac⟩

end
end Theory.PacketFamily
