import FromAxioms.ModularLocality

/-!
# Complementary supports

Projecting a standard column onto the orthogonal complement of an
arbitrary commutant orbit gives a vector whose own commutant orbit
has exactly that complementary closure.
-/
namespace FromAxioms.RelativeGraph.Resolvent
noncomputable section
open DoubleCommutant Submodule Set
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {a b c x y u v : H} {B X Y : H →L[ℂ] H}

open ModularSpectrum Filter Topology StripIntegral

open CutEntropy

theorem complement_vector (ha : Standard M a) (b : H) :
    ∃ d, orbitSpace M d = (orbitSpace M b)ᗮ := by
  let K := orbitSpace M b
  let : CompleteSpace K := (orbit_closed M b).completeSpace_coe
  let : K.HasOrthogonalProjection := HasOrthogonalProjection.ofCompleteSpace K
  let P := K.starProjection
  have hp : P ∈ M := by
    unfold P
    rw [VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M,
      range_starProjection]
    intro T ht
    exact (Module.End.mem_invtSubmodule_iff_mapsTo _).mpr fun _ hx => orbit_invariant ht hx
  have e (Y) (hy : Y ∈ M.commutant) : Y (a-P a) = Y a - P (Y a) := by
    have q := VonNeumannAlgebra.mem_commutant_iff.mp hy P hp
    rw [map_sub,← mul_apply_eq_comp Y P,← q,mul_apply_eq_comp]
  refine ⟨a-P a,le_antisymm ?_ ?_⟩
  · intro x hx
    refine orbit_induct hx (P:=fun z => z ∈ Kᗮ) K.isClosed_orthogonal ?_
    intro Y hy
    rw [e Y hy]
    exact sub_starProjection_mem_orthogonal _
  intro x hx
  have h : x-P x ∈ orbitSpace M (a-P a) := by
    refine orbit_induct (full_orbit ha x) (P:=fun z => z-P z ∈ orbitSpace M (a-P a))
      ((orbit_closed _ _).preimage (continuous_id.sub P.continuous)) ?_
    intro Y hy
    rw [← e Y hy]
    exact orbit_mem _ hy
  have p : P x = 0 := K.starProjection_apply_eq_zero_iff.mpr hx
  rwa [p,sub_zero] at h

/-- Glue two unitaries along complementary reducing subspaces. -/
theorem glue_unitaries (K : Submodule ℂ H) (cl : IsClosed (K : Set H)) (U V : UnitaryOp H)
    (u : ∀ x ∈ K, U x ∈ K) (u' : ∀ x ∈ K, U.symm x ∈ K)
    (v : ∀ x ∈ Kᗮ, V x ∈ Kᗮ) (v' : ∀ x ∈ Kᗮ, V.symm x ∈ Kᗮ) :
    ∃ F : UnitaryOp H, (∀ x ∈ K, F x = U x) ∧ (∀ x ∈ Kᗮ, F x = V x) := by
  let : CompleteSpace K := cl.completeSpace_coe
  let : K.HasOrthogonalProjection := HasOrthogonalProjection.ofCompleteSpace K
  let P := K.starProjection
  let T : H →ₗ[ℂ] H := U.toLinearEquiv.toLinearMap.comp P.toLinearMap +
    V.toLinearEquiv.toLinearMap.comp (LinearMap.id - P.toLinearMap)
  have left (x) (h : x ∈ K) : T x = U x := by
    change U (P x) + V (x-P x) = _
    rw [show P x = x from starProjection_eq_self_iff.mpr h,sub_self,map_zero,add_zero]
  have right (x) (h : x ∈ Kᗮ) : T x = V x := by
    change U (P x) + V (x-P x) = _
    rw [show P x = 0 from K.starProjection_apply_eq_zero_iff.mpr h,sub_zero,map_zero,zero_add]
  have p (x) : P x ∈ K := K.starProjection_apply_mem x
  have q (x) : x-P x ∈ Kᗮ := sub_starProjection_mem_orthogonal x
  have norm (x : H) : ‖T x‖ = ‖x‖ := by
    have i := (K.mem_orthogonal _).mp (q x) _ (p x)
    have j := (K.mem_orthogonal _).mp (v _ (q x)) _ (u _ (p x))
    have n := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ i
    rw [show P x + (x-P x) = x by abel] at n
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖U (P x) + V (x-P x)‖ ^ 2 = _
    rw [sq,sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ j,
      U.norm_map,V.norm_map,n]
  let F : H →ₗᵢ[ℂ] H := ⟨T,norm⟩
  have onto : Function.Surjective F := by
    intro y
    refine ⟨U.symm (P y) + V.symm (y-P y),?_⟩
    change T _ = _
    rw [map_add,left _ (u' _ (p y)),right _ (v' _ (q y)),U.apply_symm_apply,V.apply_symm_apply]
    abel
  exact ⟨LinearIsometryEquiv.ofSurjective F onto,left,right⟩

end
end FromAxioms.RelativeGraph.Resolvent
