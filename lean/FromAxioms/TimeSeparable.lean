import FromAxioms.TimeRealization
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Separability of the vacuum sector

The sharp spatial profiles have separable norm topology by truncation.
All word vectors lie in the closed span of a countable union of
continuous images of separable spaces. No separability assumption on
the ambient transfer representation is required.
-/
namespace FromAxioms.TimeSeparable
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

def supported (n : ℕ) : Set Spatial := {g | ∀ x : ℝ, n < |x| → g.val x = 0}

abbrev segment (n : ℕ) := Set.Icc (-(n:ℝ)) (n:ℝ)

def read (n : ℕ) (g : supported n) : C(segment n,ℝ) :=
  ⟨fun x => g.val.val x.val,g.val.val.continuous.comp continuous_subtype_val⟩

theorem small (n : ℕ) : IsSeparable (supported n) := by
  have e : Isometry (read n) := by
    refine isometry_iff_dist_eq.mpr fun g h => ?_
    change dist (read n g) (read n h) = dist g.val.val h.val.val
    apply le_antisymm
    · exact (ContinuousMap.dist_le dist_nonneg).mpr fun x =>
        (BoundedContinuousFunction.dist_le dist_nonneg).mp le_rfl x.val
    refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun x => ?_
    by_cases a : |x| ≤ n
    · exact (ContinuousMap.dist_le (f := read n g) (g := read n h) dist_nonneg).mp le_rfl
        ⟨x,abs_le.mp a⟩
    rw [g.property x (not_le.mp a),h.property x (not_le.mp a),dist_self]
    exact dist_nonneg
  let _ := e.isEmbedding.separableSpace
  exact IsSeparable.of_subtype _

theorem spatial : SeparableSpace Spatial := by
  have e : Dense (⋃ n, supported n) := by
    intro g
    let f := SliceMaps.choose g
    have d : Tendsto (fun n => restrict 0 (PlaneFocus.truncate f n)) atTop (𝓝 g) := by
      have a : restrict 0 f = g := Subtype.ext (SliceMaps.section_choose g)
      conv_rhs => rw [← a]
      exact (SliceMaps.continuous.tendsto _).comp
        (tendsto_const_nhds.prodMk_nhds (PlaneFocus.tendsto f))
    refine mem_closure_of_tendsto d (Eventually.of_forall fun n => ?_)
    obtain ⟨R,p⟩ := (PlaneFocus.compact f n).isCompact.isBounded.subset_closedBall (0:Plane)
    obtain ⟨m,a⟩ := exists_nat_gt R
    refine mem_iUnion.mpr ⟨m,fun x b => ?_⟩
    rw [SliceMaps.restrict_apply,SliceSections.apply]
    have h : PlaneFocus.truncate f n (0,x) = 0 := by
      by_contra c
      have u := p (subset_tsupport _ (show (0,x) ∈ Function.support ⇑(PlaneFocus.truncate f n)
        from c))
      rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs] at u
      exact (a.trans b).not_ge ((le_max_right _ _).trans u)
    rw [h,mul_zero]
  exact e.isSeparable_iff.mp (.iUnion small)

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
end FromAxioms.TimeSeparable
