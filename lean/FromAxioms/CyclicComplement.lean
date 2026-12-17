import FromAxioms.RelativeGraphCores
import FromAxioms.CyclicIsometry

/-!
# Cyclicity for the complementary algebra

The projection on the closed orbit of the commutant belongs to the
original algebra. A separating vector forces that projection to be
the identity. This supplies the two orbit tests used by relative graphs.
-/
namespace FromAxioms.RelativeGraph
noncomputable section
open Submodule Set Complex CyclicIsometry
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} {a : H}

theorem commutant_total
    (sep : ∀ T ∈ M, T a = 0 → T = 0) :
    Total (fun T : M.commutant => T.val a) := by
  let v := fun T : M.commutant => T.val a
  let L := span ℂ (range v)
  let K := L.topologicalClosure
  let : CompleteSpace K := L.isClosed_topologicalClosure.completeSpace_coe
  let : K.HasOrthogonalProjection := HasOrthogonalProjection.ofCompleteSpace K
  have gen (T : M.commutant) : T.val a ∈ K :=
    L.le_topologicalClosure (subset_span (mem_range_self T))
  have hp : K.starProjection ∈ M := by
    rw [VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M,range_starProjection]
    intro T ht
    apply (Module.End.mem_invtSubmodule_iff_mapsTo _).mpr
    suffices (K : Set H) ⊆ T ⁻¹' (K : Set H) from fun _ hz => this hz
    apply closure_minimal _ (L.isClosed_topologicalClosure.preimage T.continuous)
    apply show L ≤ K.comap T.toLinearMap from ?_
    apply span_le.mpr
    rintro _ ⟨B,rfl⟩
    exact gen ⟨T*B.val,mul_mem ht B.property⟩
  have e : K.starProjection = 1 := sub_eq_zero.mp
    (sep _ (sub_mem hp (one_mem M)) (by
      change K.starProjection a - a = 0
      exact sub_eq_zero.mpr (starProjection_eq_self_iff.mpr (gen ⟨1,one_mem _⟩))))
  intro x hx
  have h : x ∈ Kᗮ := by
    apply (mem_orthogonal K x).mpr
    suffices (K : Set H) ⊆ {w | ⟪w,x⟫_ℂ = 0} from fun _ h => this h
    apply closure_minimal _ (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
    intro y hy
    change y ∈ span ℂ (range v) at hy
    change ⟪y,x⟫_ℂ = 0
    induction hy using Submodule.span_induction with
    | mem y h => obtain ⟨i,rfl⟩ := h; exact hx i
    | zero => exact inner_zero_left _
    | add _ _ _ _ h k => rw [inner_add_left,h,k,add_zero]
    | smul _ _ _ h => rw [inner_smul_left,h,mul_zero]
  have z := (K.starProjection_apply_eq_zero_iff).mpr h
  rw [e] at z
  exact z

theorem opposite_eq (M : VonNeumannAlgebra H) :
    opposite M.toStarSubalgebra = (M.commutant : Set (H →L[ℂ] H)) :=
  M.coe_commutant.symm

theorem cyclic_of_total (h : Total (fun T : M => T.val a))
    (k : Total (fun T : M.commutant => T.val a)) :
    Cyclic M.toStarSubalgebra a := by
  constructor
  · intro u hu
    apply h
    intro T
    rw [← inner_conj_symm,hu T.val T.property,map_zero]
  intro v hv
  rw [opposite_eq] at hv
  apply k
  intro T
  have ht : star T.val ∈ M.commutant := star_mem T.property
  have re := hv _ ht
  have im := hv _ (M.commutant.toStarSubalgebra.toSubalgebra.toSubmodule.smul_mem I ht)
  rw [smul_apply,inner_smul_right] at im
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint]
  exact Complex.ext re (by simpa using im)

end
end FromAxioms.RelativeGraph
