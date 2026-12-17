import FromAxioms.EvaporationPurity

/-!
# Pure radiation for every pure input can still erase the whole input

The radiation state v can be any prescribed unit vector, including one
chosen to match all observations on one collapse state. The hidden system
takes the input coherently and has zero assigned cost. The calculation
tests an inference about channels. It supplies no gravitational mechanism
for such hidden degrees of freedom.
-/

namespace EvaporationErasure
open Filter FromAxioms.EvaporationRecords FromAxioms.EvaporationEndpoint
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {K I ι : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [Fintype I] (b : HilbertBasis ι ℂ K) (v : K) (hv : ‖v‖ = 1)

abbrev Input (I : Type) := EuclideanSpace ℂ I

/-- The joint map sends ψ to v ⊗ ψ. -/
def erase : Emission (Input I) K I where
  empty := 0
  branch := fun i => (EuclideanSpace.projₗ i).smulRight v
  cost := fun _ => 0
  nonneg := fun _ => le_rfl
  remnants := ∅
  balance := by
    intro ψ
    simp [norm_smul, hv, EuclideanSpace.norm_sq_eq ψ]

def output (ψ χ : Input I) (x y : K) : ℂ := ⟪χ, ψ⟫_ℂ * (⟪x, v⟫_ℂ * ⟪v, y⟫_ℂ)

theorem realizes : (erase (I := I) v hv).radiation = output v := by
  funext ψ χ x y
  simp [Emission.radiation, Emission.clean, erase, output, PiLp.inner_apply,
    inner_smul_left, inner_smul_right, Finset.sum_mul, RCLike.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem no_cost (ψ : Input I) :
    (erase v hv).residual ψ = 0 ∧ (erase v hv).remnant ψ = 0 := by
  simp [Emission.residual, Emission.remnant, erase]

theorem same_radiation (ψ : Input I) (hψ : ‖ψ‖ = 1) (x y : K) :
    output v ψ ψ x y = ⟪x, v⟫_ℂ * ⟪v, y⟫_ℂ := by
  rw [output, inner_self_eq_norm_sq_to_K, hψ, RCLike.ofReal_one, one_pow, one_mul]

include hv in
theorem preserves_trace : CompleteTrace b (output (I := I) v) := by
  intro ψ χ
  have h := (b.hasSum_inner_mul_inner v v).mul_left ⟪χ, ψ⟫_ℂ
  rw [inner_self_eq_norm_sq_to_K, hv, RCLike.ofReal_one, one_pow, mul_one] at h
  simpa only [output, mul_comm (⟪v, _⟫_ℂ)] using h

include hv in
theorem block_limit (ψ χ : Input I) :
    Tendsto (blockSquare b (output v) ψ χ) atTop (𝓝 (‖⟪χ, ψ⟫_ℂ‖ ^ 2)) := by
  let w (i : ι) := ‖⟪b i, v⟫_ℂ‖ ^ 2
  have hw : HasSum w 1 := by
    apply Complex.hasSum_ofReal.mp
    have h := b.hasSum_inner_mul_inner v v
    rw [inner_self_eq_norm_sq_to_K, hv, RCLike.ofReal_one, one_pow] at h
    rw [Complex.ofReal_one]
    convert! h using 1
    funext i
    rw [← inner_conj_symm v (b i), mul_comm, Complex.mul_conj]
    simp only [w, Complex.sq_norm]
  have ht : Tendsto (fun s : Finset ι => ∑ i ∈ s, w i) atTop (𝓝 1) := hw
  have h := (ht.mul ht).const_mul (‖⟪χ, ψ⟫_ℂ‖ ^ 2)
  rw [one_mul, mul_one] at h
  refine h.congr' (.of_forall fun s => ?_)
  rw [Finset.sum_mul_sum]
  simp only [blockSquare, output, Finset.mul_sum, norm_mul, mul_pow, w,
    ← inner_conj_symm v (b _), Complex.norm_conj]

include hv in
theorem every_pure_input (ψ : Input I) (hψ : ‖ψ‖ = 1) :
    Tendsto (blockSquare b (output v) ψ ψ) atTop (𝓝 1) := by
  have h := block_limit b v hv ψ ψ
  rw [inner_self_eq_norm_sq_to_K, hψ, RCLike.ofReal_one, one_pow, norm_one, one_pow] at h
  exact h

include hv in
theorem bell_limit (ψ a : Input I) (hψ : ‖ψ‖ = 1) (ha : ‖a‖ = 1) (ho : ⟪a, ψ⟫_ℂ = 0) :
    Tendsto (fun s => qubitPurity b (output v) ψ a s / 4) atTop (𝓝 (1 / 2)) := by
  have h := ((((every_pure_input b v hv ψ hψ).add (block_limit b v hv ψ a)).add
    (block_limit b v hv a ψ)).add (every_pure_input b v hv a ha)).div_const 4
  have ho' : ⟪ψ, a⟫_ℂ = 0 := by rw [← inner_conj_symm, ho, map_zero]
  rw [ho, ho'] at h
  norm_num at h
  exact h

include hv in
theorem fails_qubit (ψ a : Input I) (hψ : ‖ψ‖ = 1) (ha : ‖a‖ = 1) (ho : ⟪a, ψ⟫_ℂ = 0) :
    ¬ PureWithQubit b (output v) a := by
  intro hp
  have h := tendsto_nhds_unique ((hp ψ).div_const 4) (bell_limit b v hv ψ a hψ ha ho)
  norm_num [hψ, ha] at h

end
end EvaporationErasure

#print axioms EvaporationErasure.realizes
#print axioms EvaporationErasure.no_cost
#print axioms EvaporationErasure.same_radiation
#print axioms EvaporationErasure.preserves_trace
#print axioms EvaporationErasure.every_pure_input
#print axioms EvaporationErasure.bell_limit
#print axioms EvaporationErasure.fails_qubit
