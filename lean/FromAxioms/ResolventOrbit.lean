import FromAxioms.CyclicComplement

/-!
# Operators from bounded commutant orbits

If the map Y c ↦ Y u on the complementary orbit has a uniform
bound, close its graph. The first projection is an isomorphism
onto the Hilbert space, and invariance of the graph gives membership
in the original algebra.
-/
namespace FromAxioms.RelativeGraph.Resolvent
noncomputable section
open DoubleCommutant Submodule Set
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {a b c x y u v : H} {B X Y : H →L[ℂ] H}

open CyclicIsometry
open scoped NNReal

theorem orbit_total (h : Cyclic M.toStarSubalgebra c) :
    Total (fun Y : M => Y.val c) := by
  intro u hu
  exact h.right u fun T ht => by
    rw [← inner_conj_symm,hu ⟨T,ht⟩,map_zero]

omit [CompleteSpace H] in
theorem pair_bound (z : Pair H) : ‖z‖ ≤ ‖z.ofLp.1‖ + ‖z.ofLp.2‖ := by
  have e : z = vec z.ofLp.1 0 + vec 0 z.ofLp.2 := by
    apply WithLp.ofLp_injective
    simp [vec]
    rfl
  calc
    ‖z‖ = ‖vec z.ofLp.1 0 + vec 0 z.ofLp.2‖ := congrArg norm e
    _ ≤ _ := by
      simpa only [vec,WithLp.norm_toLp_fst,WithLp.norm_toLp_snd] using
        norm_add_le (vec z.ofLp.1 (0:H)) (vec 0 z.ofLp.2)

theorem realize (h : Cyclic M.commutant.toStarSubalgebra c) {L : ℝ} (hl : 0 ≤ L)
    (bnd : ∀ Y ∈ M.commutant, ‖Y u‖ ≤ L * ‖Y c‖) :
    ∃ A ∈ M, A c = u ∧ ‖A‖ ≤ L := by
  let V := orbit M.commutant.toStarSubalgebra c u
  let K := V.topologicalClosure
  let : CompleteSpace K := V.isClosed_topologicalClosure.completeSpace_coe
  let F := flat.toContinuousLinearMap.comp K.subtypeL
  let P := (ContinuousLinearMap.fst ℂ H H).comp F
  let Q := (ContinuousLinearMap.snd ℂ H H).comp F
  have bound : (K : Set (Pair H)) ⊆ {z | ‖z.ofLp.2‖ ≤ L * ‖z.ofLp.1‖} := by
    refine closure_minimal ?_ (isClosed_le (continuous_snd.comp flat.continuous).norm
      (continuous_const.mul (continuous_fst.comp flat.continuous).norm))
    rintro _ ⟨Y,hy,rfl⟩
    exact bnd Y hy
  have low : AntilipschitzWith (⟨1+L,by linarith⟩ : ℝ≥0) P := by
    apply P.antilipschitz_of_bound
    intro z
    change ‖z.val‖ ≤ (1+L) * ‖z.val.ofLp.1‖
    rw [add_mul,one_mul]
    exact (pair_bound _).trans (add_le_add_right (bound z.property) _)
  have sur : P.range = ⊤ := by
    apply full (orbit_total h) (low.isClosedEmbedding P.uniformContinuous).isClosed_range
    intro T
    exact ⟨⟨vec (T.val c) (T.val u),V.le_topologicalClosure ⟨T.val,T.property,rfl⟩⟩,rfl⟩
  let J := ContinuousLinearEquiv.ofBijective P (LinearMap.ker_eq_bot.mpr low.injective) sur
  let A := Q.comp J.symm.toContinuousLinearMap
  have inK (x : H) : vec x (A x) ∈ K := by
    have k : (J.symm x).val.ofLp.1 = x := J.apply_symm_apply x
    have e : vec x (A x) = (J.symm x).val := by
      apply WithLp.ofLp_injective
      exact Prod.ext k.symm rfl
    rw [e]
    exact (J.symm x).property
  have eq (x y : H) (k : vec x y ∈ K) : A x = y := by
    let z : K := ⟨vec x y,k⟩
    have e : J.symm x = z := J.symm_apply_eq.mpr rfl
    exact congrArg Q e
  refine ⟨A,?_,eq _ _ (V.le_topologicalClosure ⟨1,one_mem _,rfl⟩),?_⟩
  · rw [← VonNeumannAlgebra.commutant_commutant M]
    apply VonNeumannAlgebra.mem_commutant_iff.mpr
    intro T ht
    exact ContinuousLinearMap.ext fun x =>
      (eq _ _ (invariant (M:=M.commutant.toStarSubalgebra) ht c u _ (inK x))).symm
  exact ContinuousLinearMap.opNorm_le_bound _ hl fun x => bound (inK x)

end
end FromAxioms.RelativeGraph.Resolvent
