import math.EuclideanWordCompression

/-!
# A dimension bound for exact finite tests and a converse by compactness
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open Submodule CyclicIsometry WightmanDomain Filter Topology
open scoped InnerProductSpace

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {s : Table X}

def cost (L : List (List (Symbol X))) := (L.map length).sum + 1

/-- Dimension of the minimal cyclic representation. -/
def Fits (n : ℕ) (t : Table X) : Prop :=
  ∃ h : Admissible t, FiniteDimensional ℂ h.H ∧ Module.finrank ℂ h.H ≤ n

namespace Sample
variable (M : Sample X E)

theorem fits [FiniteDimensional ℂ E] {n : ℕ} (b : Module.finrank ℂ E ≤ n) :
    Fits n M.table := by
  let h := M.admissible
  obtain ⟨U,_⟩ := extension h.space.j M.vector (GramCompletion.total h.space)
    (fun p q => (WightmanDomain.gram h.space p q).trans (M.gram p q).symm)
  exact ⟨h,FiniteDimensional.of_injective U.toLinearMap U.injective,
    (LinearMap.finrank_le_finrank_of_injective (f := U.toLinearMap) U.injective).trans b⟩

theorem finite_packet (L : List (List (Symbol X))) :
    ∃ t : Table X, Fits (cost L) t ∧ (∀ w ∈ L, t w = M.table w) ∧
      ∀ i j, Variation t i j ‖M.A i - M.A j‖ := by
  classical
  let l := M.Ω :: L.flatMap M.trace
  let S := span ℂ (l.toFinset : Set E)
  let : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ l.toFinset.finite_toSet
  have sizeS : Module.finrank ℂ S ≤ cost L := by
    apply (finrank_span_le_card (R := ℂ) (l.toFinset : Set E)).trans
    rw [Finset.toFinset_coe]
    refine l.toFinset_card_le.trans_eq ?_
    simp only [l,cost,List.length_cons,List.length_flatMap,M.count]
  have mem (x : E) (hx : x ∈ l) : x ∈ S := subset_span (List.mem_toFinset.mpr hx)
  have v : M.Ω ∈ S := mem _ List.mem_cons_self
  exact ⟨(M.compression v).table,(M.compression v).fits sizeS,
    fun w hw => M.exact_entry v w fun z hz => mem z
      (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨w,hw,hz⟩)),
    fun i j => (M.compression v).variation (restrict_sub S _ _)⟩

end Sample

theorem Admissible.finite_packet (h : Admissible s) (L : List (List (Symbol X))) :
    ∃ t : Table X, Fits (cost L) t ∧ (∀ w ∈ L, t w = s w) ∧
      ∀ i j, Variation t i j ‖h.observable i - h.observable j‖ := by
  obtain ⟨t,d,e,a⟩ := h.sample.finite_packet L
  rw [h.reproduce] at e
  exact ⟨t,d,e,a⟩

/-- The finite models may be inconsistent on words outside their tests.
No embeddings between different cutoffs are required. -/
theorem of_finite (b : ∀ L : List (List (Symbol X)),
    ∃ t : Table X, Admissible t ∧ ∀ w ∈ L, t w = s w) : Admissible s := by
  classical
  choose f h e using b
  apply limit (l := atTop) (f := fun u : Finset (List (Symbol X)) => f u.toList)
    (Eventually.of_forall fun _ => h _)
  apply tendsto_pi_nhds.mpr
  intro w
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_ge_atTop ({w} : Finset (List (Symbol X)))] with u hu
  exact e _ _ (Finset.mem_toList.mpr (hu (Finset.mem_singleton_self _)))

theorem finite_iff :
    Admissible s ↔ ∀ L : List (List (Symbol X)),
      ∃ t : Table X, Fits (cost L) t ∧ ∀ w ∈ L, t w = s w := by
  constructor
  · intro h L
    obtain ⟨t,d,e,_⟩ := h.finite_packet L
    exact ⟨t,d,e⟩
  · intro b
    apply of_finite
    intro L
    obtain ⟨t,⟨h,_,_⟩,e⟩ := b L
    exact ⟨t,h,e⟩

end
end Theory.EuclideanWord
