import math.EuclideanWordSample
import math.EuclideanWordTransfer

/-!
# Existence and uniqueness of a cyclic system from separated measurements
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open CyclicDictionary CyclicIsometry WightmanDomain
open scoped InnerProductSpace

namespace Admissible
variable {X : Type*} {s : Table X} (h : Admissible s)

def sample : Sample X h.H where
  T := h.step
  pos := h.step_pos
  bound := h.step_bound
  Ω := h.vacuumVector
  normalized := h.norm_vacuum
  fixed := h.fixed
  A := h.observable
  positive := h.observable_pos
  contraction := h.contraction

theorem state_eq (w : List (Symbol X)) : h.sample.state w = h.includePacket (ket w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change h.sample.letter a (h.sample.state w) = _
    rw [ih,← prepend_ket]
    cases a with
    | none => exact h.step_apply _
    | some i => exact h.insert i _

theorem reproduce : h.sample.table = s := by
  funext w
  change ⟪h.vacuumVector,h.sample.state w⟫_ℂ = s w
  rw [h.state_eq]
  exact correlation h.space [] w

theorem cyclic : h.sample.Cyclic := by
  intro x e
  apply word_ext h.space
  intro w
  rw [inner_zero_right]
  exact (congrArg (fun y => ⟪y,x⟫_ℂ) (h.state_eq w).symm).trans (e w)

end Admissible

namespace Sample

universe u
variable {X : Type u} {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {M : Sample X H} {N : Sample X K}

/-- The test is complete. A realization may initially have states that
the vacuum never excites. The minimal reconstruction uses only visible states. -/
theorem realizable {s : Table X} :
    Admissible s ↔ ∃ (B : Type u) (_ : NormedAddCommGroup B) (_ : InnerProductSpace ℂ B)
      (_ : CompleteSpace B) (Q : Sample X B), Q.Cyclic ∧ Q.table = s := by
  constructor
  · intro h
    exact ⟨h.H,inferInstance,inferInstance,inferInstance,h.sample,h.cyclic,h.reproduce⟩
  · rintro ⟨B,_,_,_,Q,_,rfl⟩
    exact Q.admissible

theorem injective (h : M.Cyclic) : Function.Injective M.T := by
  intro x y e
  have k : M.T (x-y) = 0 := by rw [map_sub,e,sub_self]
  apply sub_eq_zero.mp
  apply h
  intro w
  have p (v : H) : ⟪M.T v,x-y⟫_ℂ = 0 := by rw [M.symmetric,k,inner_zero_right]
  cases w with
  | nil =>
    change ⟪M.Ω,x-y⟫_ℂ = 0
    rw [← M.fixed]
    exact p _
  | cons a w =>
    cases a with
    | none => exact p (M.state w)
    | some i => exact p (M.A i (M.T (M.state w)))

theorem dense [CompleteSpace H] (h : M.Cyclic) : DenseRange M.T := by
  have t : Total M.T := by
    intro x e
    apply injective h
    rw [map_zero]
    apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
    rw [← M.symmetric]
    exact e _
  change Dense (LinearMap.range M.T.toLinearMap : Set H)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  exact full t (Submodule.isClosed_topologicalClosure _)
    (fun x => Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x))

def Matches (M : Sample X H) (N : Sample X K) (U : H ≃ₗᵢ[ℂ] K) :=
  U M.Ω = N.Ω ∧ (∀ x, U (M.T x) = N.T (U x)) ∧ ∀ i x, U (M.A i x) = N.A i (U x)

variable {U : H ≃ₗᵢ[ℂ] K}

theorem Matches.dictionary (e : M.Matches N U) : Dictionary M.letters N.letters M.Ω N.Ω U := by
  refine ⟨e.1,?_⟩
  rintro (_|i) x
  · exact e.2.1 x
  · change U (M.T (M.A i (M.T x))) = N.T (N.A i (N.T (U x)))
    rw [e.2.1,e.2.2,e.2.1]

theorem Matches.table (e : M.Matches N U) : M.table = N.table :=
  funext e.dictionary.responses

variable [CompleteSpace H] [CompleteSpace K]

omit [CompleteSpace K] in
theorem matches_of_dictionary (m : M.Cyclic) (n : N.Cyclic)
    (e : Dictionary M.letters N.letters M.Ω N.Ω U) : M.Matches N U := by
  have t : ∀ x, U (M.T x) = N.T (U x) := e.2 none
  refine ⟨e.1,t,fun i => ?_⟩
  apply congrFun
  exact (dense m).equalizer (U.continuous.comp (M.A i).continuous)
    ((N.A i).continuous.comp U.continuous) (funext fun x => by
      apply injective n
      change N.T (U (M.A i (M.T x))) = N.T (N.A i (U (M.T x)))
      rw [← t,t x]
      exact e.2 (some i) x)

theorem criterion (m : M.Cyclic) (n : N.Cyclic) :
    M.table = N.table ↔ ∃! U, M.Matches N U := by
  constructor
  · intro h
    obtain ⟨U,e,u⟩ := of_responses m n M.paired N.paired (congrFun h)
    exact ⟨U,matches_of_dictionary m n e,fun _ a => u _ a.dictionary⟩
  · rintro ⟨_,e,_⟩
    exact e.table

end Sample

end
end Theory.EuclideanWord
