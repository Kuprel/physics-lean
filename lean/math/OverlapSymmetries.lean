import math.IdentifiedSymmetries

/-!
# Symmetry from a single pure reference in each comparison

The output of a map of preparations need only be valid and have the
correct overlaps against images of pure inputs. Neither onto-ness nor
preservation of mixtures is assumed. The real span of the graph has no
vertical or horizontal kernel, by separation and finite dimension.
-/

namespace Theory.MeasuredSymmetries
noncomputable section
open Matrix Set ModelOperations StateAutomorphisms KadisonWigner Universal
open scoped ComplexOrder

variable {V : Type} [AddCommGroup V] [Module ℝ V] {P : Operations V}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {C : V →ᵃ[ℝ] Matrix ι ι ℂ} {f : V → V}
local notation "M" => Matrix ι ι ℂ

/-- Only the second member of each pair has to be a pure probe. -/
def PureOverlaps (P : Operations V) (C : V →ᵃ[ℝ] M) (f : V → V) : Prop :=
  MapsTo f P.states P.states ∧
    ∀ x ∈ P.states, ∀ y ∈ P.states, ∀ v : ι → ℂ, star v ⬝ᵥ v = 1 →
      C y = ketbra v v → (C (f x) * C (f y)).trace.re = (C x * C y).trace.re

omit [Fintype ι] [DecidableEq ι] in
private theorem graph_dims {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (A B : E →ₗ[ℝ] M) (le : LinearMap.range B ≤ LinearMap.range A)
    (hi : Function.Injective B) :
    LinearMap.range B = LinearMap.range A ∧ Function.Injective A := by
  have eq := Submodule.eq_of_le_of_finrank_le le
    ((LinearMap.finrank_range_le A).trans_eq (LinearMap.finrank_range_of_inj hi).symm)
  refine ⟨eq,LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp ?_)⟩
  have h := LinearMap.finrank_range_add_finrank_ker A
  rwa [← eq,LinearMap.finrank_range_of_inj hi,add_eq_left] at h

/-- The two coordinate projections of the real graph span have the same
range. Positivity of the inverse on normalized states follows by testing
against rank-one projectors. -/
theorem symmetry_of_overlaps (convex : Convex ℝ P.states) (chart : BijOn C P.states (densities ι))
    (hf : PureOverlaps P C f) : Symmetry P f := by
  let W := Submodule.span ℝ ((fun x => (C x,C (f x))) '' P.states)
  let A := (LinearMap.fst ℝ M M).domRestrict W
  let B := (LinearMap.snd ℝ M M).domRestrict W
  let g (x) (hx : x ∈ P.states) : W :=
    ⟨(C x,C (f x)),Submodule.subset_span (mem_image_of_mem _ hx)⟩
  have span (z : M × M) (hz : z ∈ W) :
      z.1.IsHermitian ∧ z.1.trace = z.2.trace ∧ z.2 ∈ LinearMap.range A ∧
      ∀ y ∈ P.states, ∀ v : ι → ℂ, star v ⬝ᵥ v = 1 → C y = ketbra v v →
        (z.2 * C (f y)).trace.re = (z.1 * C y).trace.re := by
    induction hz using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x,hx,rfl⟩ := h
      exact ⟨(chart.mapsTo hx).1.isHermitian,
        (chart.mapsTo hx).2.trans (chart.mapsTo (hf.1 hx)).2.symm,
        ⟨g _ (hf.1 hx),rfl⟩,hf.2 x hx⟩
    | zero => exact ⟨isHermitian_zero,rfl,Submodule.zero_mem _,by simp⟩
    | add z w _ _ u v =>
      refine ⟨u.1.add v.1,?_,Submodule.add_mem _ u.2.2.1 v.2.2.1,?_⟩
      · simp only [Prod.fst_add,Prod.snd_add,trace_add,u.2.1,v.2.1]
      · intro y hy t ht e
        simp only [Prod.fst_add,Prod.snd_add,add_mul,trace_add,Complex.add_re,
          u.2.2.2 y hy t ht e,v.2.2.2 y hy t ht e]
    | smul a z _ u =>
      refine ⟨u.1.smul (IsSelfAdjoint.all _),?_,Submodule.smul_mem _ a u.2.2.1,?_⟩
      · simp only [Prod.smul_fst,Prod.smul_snd,trace_smul,u.2.1]
      · intro y hy t ht e
        simp only [Prod.smul_fst,Prod.smul_snd,Matrix.smul_mul,trace_smul,Complex.smul_re,
          u.2.2.2 y hy t ht e]
  have info (z : W) : (A z).IsHermitian ∧ (A z).trace = (B z).trace ∧
      B z ∈ LinearMap.range A ∧
      ∀ v : ι → ℂ, star v ⬝ᵥ v = 1 → ∃ D ∈ densities ι,
        (B z * D).trace.re = (A z * ketbra v v).trace.re := by
    obtain ⟨herm,tr,mem,test⟩ := span _ z.property
    refine ⟨herm,tr,mem,?_⟩
    intro v hv
    obtain ⟨y,hy,eq⟩ := chart.surjOn (ketbra_mem hv)
    exact ⟨_,chart.mapsTo (hf.1 hy),eq ▸ test y hy v hv eq⟩
  have inj : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro z hz
    change B z = 0 at hz
    have zero : A z = 0 := by
      apply (eq_iff_pure (info z).1 isHermitian_zero).mpr
      intro v hv
      obtain ⟨D,_,eq⟩ := (info z).2.2.2 v hv
      rw [← eq,hz,zero_mul,zero_mul]
    exact Subtype.ext (Prod.ext zero hz)
  obtain ⟨same,faithful⟩ := graph_dims A B (by
    rintro _ ⟨z,rfl⟩
    exact (info z).2.2.1) inj
  refine ⟨Subset.antisymm (image_subset_iff.mpr hf.1) ?_,?_⟩
  · intro y hy
    have mem : C y ∈ LinearMap.range B := same.symm ▸ (show C y ∈ LinearMap.range A from
      ⟨g y hy,rfl⟩)
    obtain ⟨z,hz⟩ := mem
    have hA : A z ∈ densities ι := by
      refine ⟨positive_of_pure (info z).1 ?_,(info z).2.1.trans (hz ▸ (chart.mapsTo hy).2)⟩
      intro v hv
      obtain ⟨D,hD,e⟩ := (info z).2.2.2 v hv
      rw [← e,hz]
      exact (Capacity.trace_mul_posSemidef_nonneg _ _ (chart.mapsTo hy).1 hD.1).1
    obtain ⟨x,hx,eq⟩ := chart.surjOn hA
    exact ⟨x,hx,chart.injOn (hf.1 hx) hy
      ((congrArg B (faithful (show A (g x hx) = A z from eq))).trans hz)⟩
  · intro x hx y hy a b ha hb hab
    have hz := convex hx hy ha hb hab
    have step : g _ hz = a • g x hx + b • g y hy := by
      apply faithful
      rw [map_add,map_smul,map_smul]
      exact mix_chart C x y hab
    apply chart.injOn (hf.1 hz) (convex (hf.1 hx) (hf.1 hy) ha hb hab)
    rw [mix_chart _ _ _ hab]
    change B (g _ hz) = _
    rw [step,map_add,map_smul,map_smul]
    rfl

theorem overlap_iff (convex : Convex ℝ P.states) (chart : BijOn C P.states (densities ι)) :
    PureOverlaps P C f ↔ Symmetry P f := by
  refine ⟨symmetry_of_overlaps convex chart,fun h => ⟨h.valid,?_⟩⟩
  exact fun x hx y hy _ _ _ => congrArg Complex.re ((classify convex chart h).overlap x hx y hy)

open ThreeDimensions PairTables StateCount

/-- An oriented chart of normalized pair tables determines a common
coordinate system for all preparation symmetries. The overlap criterion
does not need closure of the physical controls. -/
theorem pair_symmetries {A D : StateCount.System.{0}} (O : Operations D.Space)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {S : Set W}
    (R : WeightedChart A S) (L : LocalTables A A D)
    (K : W ≃ᵃ[ℝ] (Coord 2 → ℝ)) (J : PairWigner.Chart)
    (base : O.states = normalized R L) (orient : J '' pairStates R L K = TwoBits.qubitPairs) :
    ∃ C : D.Space →ᵃ[ℝ] PairWigner.Mat,
      BijOn C O.states (densities PairWigner.Index) ∧
      (∀ f, PureOverlaps O C f ↔ Symmetry O f) ∧
      (∀ f, Symmetry O f → Classified O C f) ∧
      ∀ U, Uᴴ * U = 1 →
        (∃ f, Symmetry O f ∧ ∀ x ∈ O.states, C (f x) = conjN U (C x)) ∧
        (∃ f, Symmetry O f ∧ ∀ x ∈ O.states, C (f x) = conjN U (C x)ᵀ) := by
  have convex : Convex ℝ O.states := by
    rw [base]
    exact normalized_convex R L
  let T := pairTriple R L K
  have ht : BijOn T O.states (pairStates R L K) := by
    rw [base]
    exact ⟨fun x hx => ⟨x,hx,rfl⟩,pairTriple_injOn _ _ _,Subset.rfl⟩
  have hj : BijOn J (pairStates R L K) TwoBits.qubitPairs :=
    ⟨fun _ hx => orient.subset ⟨_,hx,rfl⟩,J.injective.injOn,orient.symm.subset⟩
  let C := PairPauli.pairAffine.comp (J.toLinearMap.toAffineMap.comp T.toAffineMap)
  have chart : BijOn C O.states (densities PairWigner.Index) :=
    pauli_chart.comp (hj.comp ht)
  exact ⟨C,chart,fun _ => overlap_iff convex chart,fun _ => classify convex chart,
    fun _ => both_forms convex chart⟩

end
end Theory.MeasuredSymmetries
