import math.TimeSeparable
import physics.TimeRealization

/-!
# Separability of the vacuum sector

The sharp spatial profiles have separable norm topology by truncation.
All word vectors lie in the closed span of a countable union of
continuous images of separable spaces. No separability assumption on
the ambient transfer representation is required.
-/
namespace Theory.TimeSeparable
open Filter Topology TopologicalSpace Set MeasureTheory
open BulkDistribution (Test Plane)
open SectionDecay (Profiles Tests)
open SliceMaps (Spatial restrict)
open TimeRealization (Space embed)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open ScalarHamiltonian (K)
open SharpAnalytic (tube vec)
open scoped InnerProductSpace
noncomputable section

variable {t : ℝ} {ht : Weak t} (A : Model ht)

def generate (k : ℕ) (p : tube k × Profiles k) := vec A p.1.val p.2

theorem continuous (k : ℕ) : Continuous (generate A k) :=
  continuous_iff_continuousAt.mpr fun p =>
    (SharpAnalytic.joint_vec A p.1.property p.2).comp (x := p)
      (f := fun u : tube k × Profiles k => (u.1.val,u.2))
      (((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousAt)

def core : Submodule ℂ (K A) := Submodule.span ℂ (⋃ k, Set.range (generate A k))
def sector := (core A).topologicalClosure

theorem countable : IsSeparable (sector A : Set (K A)) := by
  let _ := spatial
  have h : IsSeparable (⋃ k, Set.range (generate A k)) :=
    .iUnion fun k => isSeparable_range (continuous A k)
  exact h.span.closure

theorem vector {k : ℕ} (F : Tests k) : TimeVectors.vector A k F ∈ sector A := by
  refine (core A).isClosed_topologicalClosure.mem_of_tendsto (TimeVectors.tendsto A F) ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 2 from zero_lt_two)] with y hy
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  intro u hu
  rw [TimeKernel.J,← integral_inner (TimeKernel.integrable (TimeVectors.family A k) F hy.1 hy.2)]
  apply integral_eq_zero_of_ae
  apply ae_of_all
  intro r
  have b : TimeVectors.kernel A k r y (SectionDecay.q r F) ∈ core A := by
    rw [TimeVectors.value A r hy.1]
    exact Submodule.subset_span (mem_iUnion.mpr ⟨k,
      ⟨(⟨TimeGaps.positions r y,TimeGaps.below r hy.1⟩,SectionDecay.q r F),rfl⟩⟩)
  exact (core A).le_orthogonal_orthogonal b u hu

theorem included (M : Space A) (x : M.F) : embed A M x ∈ sector A := by
  refine M.dense.induction_on x
    ((core A).isClosed_topologicalClosure.preimage (embed A M).continuous) ?_
  intro w
  rw [TimeRealization.embed_j]
  induction w using WightmanDomain.induction with
  | zero => rw [map_zero]; exact (sector A).zero_mem
  | add u v h j => rw [map_add]; exact (sector A).add_mem h j
  | smul a v h => rw [map_smul]; exact (sector A).smul_mem a h
  | word l =>
    rw [TimeWords.single,← List.ofFn_get l,TimeWords.tensor]
    exact vector A _

theorem separable (M : Space A) : SeparableSpace M.F := by
  let _ : SeparableSpace (sector A) := (countable A).separableSpace
  let J (x : M.F) : sector A := ⟨_,included A M x⟩
  have h : Isometry J := isometry_iff_dist_eq.mpr fun x y => (embed A M).isometry.dist_eq x y
  exact h.isEmbedding.separableSpace

end
end Theory.TimeSeparable
