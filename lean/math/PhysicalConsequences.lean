import math.StaticExperiments
import math.PhysicalInputs
import math.PremiseLinks

/-! # What the propagation, spectrum and static experiments imply -/
namespace Theory.PhysicalConsequences
open StaticExperiments Filter Set Topology
open scoped NNReal
noncomputable section

/-- A lower bound gives a sharp spectral edge. For nonempty data it is
approached at every positive resolution, and closed data contain it. -/
theorem sharp_edge {s : Set ℝ} (h : BddBelow s) :
    (∀ x ∈ s, sInf s ≤ x) ∧ (s.Nonempty →
      IsGLB s (sInf s) ∧ (∀ ε : ℝ, 0 < ε → ∃ x ∈ s, x < sInf s + ε) ∧
        (IsClosed s → IsLeast s (sInf s))) := by
  refine ⟨fun _ hx => csInf_le h hx, fun ne => ?_⟩
  exact ⟨isGLB_csInf ne h, fun _ hp => exists_lt_of_csInf_lt ne (lt_add_of_pos_right _ hp),
    fun closed => ⟨closed.csInf_mem ne h, (isGLB_csInf ne h).1⟩⟩

/-- Steps inside one closed forward cone compose. Elapsed times add along
a chain and the triangle inequality bounds the displacement. -/
theorem chain_cone {Event V : Type*} [SeminormedAddCommGroup V] {R : Event → Event → Prop}
    (time : Event → ℝ) (place : Event → V) {c : ℝ}
    (step : ∀ a b, R a b → ‖place b - place a‖ ≤ c * (time b - time a)) {a b : Event}
    (chain : Relation.ReflTransGen R a b) : ‖place b - place a‖ ≤ c * (time b - time a) := by
  induction chain with
  | refl => simp
  | @tail x y _ link bound =>
    calc ‖place y - place a‖ = ‖(place y - place x) + (place x - place a)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖place y - place x‖ + ‖place x - place a‖ := norm_add_le _ _
      _ ≤ c * (time y - time x) + c * (time x - time a) := add_le_add (step x y link) bound
      _ = c * (time y - time a) := by ring

/-- Two events in each other's closed forward cone have the same time
and the same place. -/
theorem cone_antisymm {V : Type*} [NormedAddCommGroup V] {c s t : ℝ} {x y : V} (hc : 0 < c)
    (forth : ‖y - x‖ ≤ c * (t - s)) (back : ‖x - y‖ ≤ c * (s - t)) : s = t ∧ x = y := by
  have swap : ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y
  have zero : ‖y - x‖ = 0 := by
    have total : ‖y - x‖ + ‖x - y‖ ≤ c * (t - s) + c * (s - t) := add_le_add forth back
    have cancel : c * (t - s) + c * (s - t) = 0 := by ring
    linarith [norm_nonneg (y - x)]
  have later : 0 ≤ t - s := nonneg_of_mul_nonneg_right (zero.symm.le.trans forth) hc
  have earlier : 0 ≤ s - t := nonneg_of_mul_nonneg_right ((swap.trans zero).symm.le.trans back) hc
  exact ⟨by linarith, (sub_eq_zero.mp (norm_eq_zero.mp zero)).symm⟩

variable {Pair Screen : Type*} (T : StaticTest Pair Screen)

open PhysicalInputs
variable {ι : Type*} (g : ι → ℝ)

/-- Explicit physical input. If the candidate channel decouples from
all species then it cannot produce this observed tail. -/
def StaticResponse : Prop :=
  (∀ i, g i = 0) → ∀ᶠ r in atTop, T.bare T.pair r = 0

def ConnectedSpecies (meet : ι → ι → Prop) : Prop :=
  ∀ i j, Relation.EqvGen meet i j

def CollisionTests (meet : ι → ι → Prop) : Prop :=
  ∀ i j, meet i j → Collision (g i) (g j)
end
end Theory.PhysicalConsequences
