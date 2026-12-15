import FromAxioms.PairTables

/-!
# The quantum model on the weighted tables

A Pauli reading of the very Kronecker table used for counting gives the
trace pairing, at arbitrary weight. The pole is the z axis.
-/

namespace FromAxioms.QuantumReadings

open Set Metric Matrix ThreeDimensions TwoBits StateCount QuantumCone BitCoords PairTables Turns
open scoped TensorProduct Kronecker ComplexOrder

noncomputable section

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => quantumSystem 2
local notation "P" => quantumSystem 4
local notation "L" => quantumTables 2 2
local notation "C" => blochChart
local notation "I₂" => Fin 2 × Fin 2
local notation "M₄" => Matrix I₂ I₂ ℂ
local notation "S" => closedBall (0 : E) 1

/-- The Pauli labels put z at the pole and x,y across it. -/
def axes : Coord 2 ≃ Fin 3 where
  toFun := Sum.elim (fun _ => 2) Fin.castSucc
  invFun := ![Sum.inr 0, Sum.inr 1, Sum.inl ()]
  left_inv := by
    rintro (⟨⟩ | i)
    · rfl
    · fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

def labels : E ≃ₗ[ℝ] (Coord 2 → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).trans (LinearEquiv.funCongrLeft ℝ ℝ axes)

theorem labels_norm (x : E) : labels x ⬝ᵥ labels x = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, labels, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply,
    star_trivial]
  exact Equiv.sum_comp axes (fun j => x.ofLp j * x.ofLp j)

theorem labels_ball : labels '' S = unitBall 2 := by
  ext y
  rw [LinearEquiv.image_eq_preimage_symm, mem_preimage, mem_closedBall_zero_iff, unitBall,
    mem_ofPred_eq, ← sq_le_one_iff₀ (norm_nonneg _), ← labels_norm, labels.apply_symm_apply]

def unpack (z : (P).Space) : M₄ := z.val.submatrix finProdFinEquiv finProdFinEquiv

theorem unpack_hermitian (z : (P).Space) : (unpack z).IsHermitian :=
  ((mem_span_iff _).mp z.property).submatrix _

theorem unpack_product (x y : (Q).Space) :
    unpack (kronEquiv 2 2 (x ⊗ₜ y)) = x.val ⊗ₖ y.val := by
  change (kr x.val y.val).submatrix finProdFinEquiv finProdFinEquiv = _
  simp [kr, Matrix.submatrix_submatrix]

local notation "K" => labels.toAffineEquiv

theorem single_trace (x : (Q).Space) (e : Rule 2) :
    (homog C (ruleOf K e) x : ℂ) = (x.val * ruleMatrix e).trace := by
  have h := (mem_span_iff _).mp x.property
  have hd (i) : (x.val i i).im = 0 := by
    have he := congrArg Complex.im (h.apply i i)
    simp at he
    linarith
  have ho : x.val 0 1 = star (x.val 1 0) := (h.apply _ _).symm
  have hu (a : E) :
      (ruleOf K e).linear a = e.2 ⬝ᵥ labels a := by
    have he := congrFun (ruleOf K e).decomp a
    change ruleOf K e a = (ruleOf K e).linear a + ruleOf K e 0 at he
    simp [ruleOf_apply, TwoBits.eval] at he
    linarith
  rw [homog_apply, hu, ruleOf_apply]
  change (↑((qubitCoords x.val).1 * TwoBits.eval e (labels 0) +
    e.2 ⬝ᵥ labels (BitCoords.toEuclidean (qubitCoords x.val).2)) : ℂ) = _
  rw [map_zero]
  have h0 (a) : (BitCoords.toEuclidean a).ofLp 0 = a.1 := rfl
  have h1 (a) : (BitCoords.toEuclidean a).ofLp 1 = a.2.1 := rfl
  have h2 (a) : (BitCoords.toEuclidean a).ofLp 2 = a.2.2 := rfl
  apply Complex.ext <;>
    simp [TwoBits.eval, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, labels, axes,
      h0, h1, h2, qubitCoords, ruleMatrix, pauli_zero, pauli_one, pauli_pole,
      Qubit.σx, Qubit.σy, Qubit.σz, Matrix.trace_fin_two, Matrix.mul_apply, ho, hd] <;> ring

theorem readings_trace (z : (P).Space) :
    readings C L K z = traceTable (unpack z) := by
  refine LinearMap.ext fun e => LinearMap.ext fun f => ?_
  change pairOdds C L z (ruleOf K e) (ruleOf K f) = _
  rw [pairOdds_apply, traceTable_apply]
  obtain ⟨t, rfl⟩ := (kronEquiv 2 2).surjective z
  change TensorProduct.dualDistrib ℝ (Q).Space (Q).Space _
    ((kronEquiv 2 2).symm (kronEquiv 2 2 t)) = _
  rw [LinearEquiv.symm_apply_apply]
  induction t with
  | zero => simp [unpack]
  | add u v hu hv =>
    rw [map_add, hu, hv, map_add]
    simp [unpack, Matrix.submatrix_add, Matrix.add_mul, Matrix.trace_add]
  | tmul x y =>
    rw [TensorProduct.dualDistrib_apply, unpack_product, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker, ← single_trace, ← single_trace]
    simp

theorem triple_bloch (z : (P).Space) : pairTriple C L K z = blochPair (unpack z) := by
  change tripleOf (readings C L K z) = _
  rw [readings_trace, tripleOf_traceTable]

theorem total_trace (z : (P).Space) : total C L z = (unpack z).trace.re := by
  rw [← readings_sure C L K, readings_trace, traceTable_apply]
  simp [ruleMatrix, sure]

theorem positive : LocalOddsNonneg C L := by
  intro z hz e f he hf
  obtain ⟨u, rfl⟩ := (ruleOf K).surjective e
  obtain ⟨v, rfl⟩ := (ruleOf K).surjective f
  change 0 ≤ readings C L K z u v
  rw [readings_trace, traceTable_apply]
  have hp : (unpack z).PosSemidef := (show z.val.PosSemidef from hz).submatrix _
  exact (Capacity.trace_mul_posSemidef_nonneg _ _ hp
    ((ruleMatrix_posSemidef ((isMeasurement_iff K labels_ball u).mpr he)).kronecker
      (ruleMatrix_posSemidef ((isMeasurement_iff K labels_ball v).mpr hf)))).1

end
end FromAxioms.QuantumReadings
