import FromAxioms.QuantumReadings
import FromAxioms.QubitFromModel
import FromAxioms.PairLocal

/-!
# The complex quantum model for the counted bit and its pair

The same product basis gives the count, the agreement face, and the
action of local rotations. The example uses SO(3) for a bit and unitary
conjugation on the pair. It needs no classification of sphere groups.
-/

namespace FromAxioms.QuantumSystems
open QuantumReadings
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
local notation "K" => labels.toAffineEquiv
local notation "G" => (Matrix.specialOrthogonalGroup (Coord 2) ℝ)
local notation "H" => (Matrix.unitaryGroup I₂ ℂ)
local notation "ix" => (finProdFinEquiv (m := 2) (n := 2))

def pack (X : M₄) (hx : X.IsHermitian) : (P).Space :=
  ⟨X.submatrix (ix).symm (ix).symm, hermitian_mem_span (hx.submatrix (ix).symm)⟩

@[simp] theorem unpack_pack (X : M₄) (hx) : unpack (pack X hx) = X := by
  simp [unpack, pack, Matrix.submatrix_submatrix]

theorem unpack_inj : Function.Injective unpack := by
  intro x y h
  apply Subtype.ext
  simpa [unpack, Matrix.submatrix_submatrix] using congrArg
    (fun A : M₄ => A.submatrix finProdFinEquiv.symm finProdFinEquiv.symm) h

theorem unpack_cone (x : (P).Space) : x ∈ (P).cone ↔ (unpack x).PosSemidef := by
  refine ⟨fun hx => (show x.val.PosSemidef from hx).submatrix _, fun hx => ?_⟩
  change x.val.PosSemidef
  simpa [unpack, Matrix.submatrix_submatrix] using hx.submatrix finProdFinEquiv.symm

def matching : (Q).Space →ₗ[ℝ] (P).Space where
  toFun x := pack (onMatching x.val) (onMatching_isHermitian ((mem_span_iff _).mp x.property))
  map_add' x y := by
    apply Subtype.ext
    ext i j
    simp [pack, onMatching, ite_add_ite]
  map_smul' t x := by
    apply Subtype.ext
    ext i j
    simp [pack, onMatching, smul_ite]

theorem unpack_matching (x) : unpack (matching x) = onMatching x.val := by simp [matching]

def mismatch : (P).Space →ₗ[ℝ] ℝ where
  toFun x := (unpack x (0,1) (0,1)).re + (unpack x (1,0) (1,0)).re
  map_add' x y := by simp [unpack]; ring
  map_smul' t x := by simp [unpack]; ring

def matchingFace : ProperFace Q P where
  embed := matching
  faithful x _ y _ h := by
    have he := congrArg unpack h
    rw [unpack_matching, unpack_matching] at he
    apply Subtype.ext
    ext i j
    simpa [onMatching] using Matrix.ext_iff.mpr he (i,i) (j,j)
  effect := mismatch
  nonneg x hx := add_nonneg (((unpack_cone x).mp hx).diag_nonneg).1
    (((unpack_cone x).mp hx).diag_nonneg).1
  face := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      constructor
      · rw [unpack_cone, unpack_matching, onMatching_posSemidef_iff]
        exact hx
      · simp [mismatch, unpack_matching, onMatching]
    · rintro ⟨hz,h0⟩
      have hp := (unpack_cone z).mp hz
      have h1 : 0 ≤ (unpack z (0,1) (0,1)).re := hp.diag_nonneg.1
      have h2 : 0 ≤ (unpack z (1,0) (1,0)).re := hp.diag_nonneg.1
      change (unpack z (0,1) (0,1)).re + (unpack z (1,0) (1,0)).re = 0 at h0
      obtain ⟨X,hX⟩ := eq_onMatching_of_diag_zero hp
        (posSemidef_diag_eq_zero hp (by linarith)) (posSemidef_diag_eq_zero hp (by linarith))
      rw [hX, onMatching_posSemidef_iff] at hp
      refine ⟨⟨X, hermitian_mem_span hp.isHermitian⟩, hp, unpack_inj ?_⟩
      rw [unpack_matching, hX]
  possible := by
    have ho : (1 : M₄).PosSemidef := PosSemidef.one
    refine ⟨pack 1 ho.isHermitian, (unpack_cone _).mpr (by simpa), ?_⟩
    norm_num [mismatch, Matrix.one_apply]

/-- The zero-probability face of the two disagreement outcomes is a bit. -/
def shared : PairFaceIsBit C L where
  face := matchingFace
  test := ruleOf K (yes (pole 2))
  valid := (isMeasurement_iff K labels_ball _).mp (yes_isMeasurement pole_dotProduct_pole.le)
  poleState := labels.symm (pole 2)
  pure := pure_of_unit K labels_ball pole_dotProduct_pole
  yes := by
    rw [ruleOf_apply]
    rw [show (K) (labels.symm (pole 2)) = pole 2 from labels.apply_symm_apply _]
    simp only [TwoBits.eval, yes, smul_dotProduct, pole_dotProduct_pole]
    norm_num
  no := by
    refine ⟨labels.symm (-pole 2), (pure_of_unit K labels_ball
      (x := -pole 2) (by rw [neg_dotProduct_neg, pole_dotProduct_pole])).1, ?_⟩
    rw [ruleOf_apply]
    rw [show (K) (labels.symm (-pole 2)) = -pole 2 from labels.apply_symm_apply (-pole 2)]
    simp only [TwoBits.eval, yes, smul_dotProduct, dotProduct_neg, pole_dotProduct_pole]
    norm_num
  weight x := by
    change total C L (matching x) = (qubitCoords x.val).1
    rw [total_trace, unpack_matching, onMatching_trace, Matrix.trace_fin_two]
    rfl
  mismatch z := by
    have hm : AffineMap.const ℝ E (1 : ℝ) - ruleOf K (yes (pole 2)) =
        ruleOf K (yes (-pole 2)) := by
      rw [← ruleOf_sure, ← map_sub]
      congr 1
      ext <;> norm_num [sure, yes]
    rw [hm]
    change mismatch z = readings C L K z (yes (pole 2)) (yes (-pole 2)) +
      readings C L K z (yes (-pole 2)) (yes (pole 2))
    have h0 : ruleMatrix (yes (pole 2)) = !![1, 0; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [ruleMatrix, yes, pole, pauli, Qubit.σz, Fintype.sum_sum_type]
    have h1 : ruleMatrix (yes (-pole 2)) = !![0, 0; 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [ruleMatrix, yes, pole, pauli, Qubit.σz, Fintype.sum_sum_type]
    rw [readings_trace, traceTable_apply, traceTable_apply, h0, h1]
    simp [mismatch, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

instance rotationTopology : IsTopologicalGroup G where
  continuous_mul := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  continuous_inv := by
    apply Continuous.subtype_mk
    change Continuous fun A : G => A.valᵀ
    fun_prop

theorem rotation_compact : IsCompact rotationsThree := by
  have hb : IsCompact {A : Matrix (Coord 2) (Coord 2) ℝ | ∀ i j, A i j ∈ Icc (-1 : ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_pi_infinite fun _ => isCompact_Icc)
  refine hb.of_isClosed_subset rotations_bitGroup.closed ?_
  intro A hA i j
  have he := congrArg (fun M : Matrix (Coord 2) (Coord 2) ℝ => M j j)
    (rotations_bitGroup.orthogonal _ hA)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at he
  have hle := Finset.single_le_sum (f := fun k => A k j * A k j)
    (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
  constructor <;> nlinarith

instance rotationCompact : CompactSpace G := isCompact_iff_compactSpace.mp rotation_compact

def rotate : G →* (E →L[ℝ] E) where
  toFun A :=
    (labels.symm.toLinearMap ∘ₗ A.val.mulVecLin ∘ₗ labels.toLinearMap).toContinuousLinearMap
  map_one' := by
    ext x : 1
    change labels.symm ((1 : Matrix (Coord 2) (Coord 2) ℝ) *ᵥ labels x) = x
    simp
  map_mul' A B := by
    ext x : 1
    change labels.symm ((A.val * B.val) *ᵥ labels x) =
      labels.symm (A.val *ᵥ labels (labels.symm (B.val *ᵥ labels x)))
    rw [labels.apply_symm_apply, Matrix.mulVec_mulVec]

theorem rotate_apply (A : G) (x : E) : labels (rotate A x) = A.val *ᵥ labels x :=
  labels.apply_symm_apply _

theorem rotate_paths : PurePaths rotate S := by
  intro a ha b hb
  rw [StrictConvexSpace.extremePoints_closedBall_eq_sphere, mem_sphere_zero_iff_norm] at ha hb
  obtain ⟨A, hA, hj, he⟩ := rotations_bitGroup.transitive (labels a) (labels b)
    (by rw [labels_norm, ha, one_pow]) (by rw [labels_norm, hb, one_pow])
  exact ⟨⟨A,hA⟩, hj.joined_subtype, labels.injective ((rotate_apply _ _).trans he)⟩

def conjugate (U : H) : (P).Space →ₗ[ℝ] (P).Space where
  toFun z := pack (U.val * unpack z * U.valᴴ) (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (unpack_hermitian z).eq, Matrix.mul_assoc])
  map_add' x y := by
    apply unpack_inj
    have ha (a b : (P).Space) : unpack (a + b) = unpack a + unpack b := rfl
    simp only [ha, unpack_pack, Matrix.mul_add, Matrix.add_mul]
  map_smul' t x := by
    apply unpack_inj
    have hs (a : (P).Space) : unpack (t • a) = t • unpack a := rfl
    simp only [RingHom.id_apply, hs, unpack_pack, Matrix.mul_smul, Matrix.smul_mul]

@[simp] theorem unpack_conjugate (U : H) (z) :
    unpack (conjugate U z) = U.val * unpack z * U.valᴴ := by simp [conjugate]

theorem conjugate_one (z) : conjugate 1 z = z := by
  apply unpack_inj
  rw [unpack_conjugate]
  change 1 * unpack z * (1 : M₄)ᴴ = _
  simp

theorem conjugate_mul (U V : H) (z) : conjugate (U * V) z = conjugate U (conjugate V z) := by
  apply unpack_inj
  rw [unpack_conjugate, unpack_conjugate, unpack_conjugate]
  change (U.val * V.val) * unpack z * (U.val * V.val)ᴴ = _
  simp [Matrix.mul_assoc]

set_option maxHeartbeats 600000 in
/-- Unitary conjugation acts reversibly on the weighted pair preparations. -/
def action : PairAction C L H where
  act :=
    { toFun := fun U =>
        { toLinearMap := conjugate U
          invFun := conjugate U⁻¹
          left_inv := fun z => by
            change conjugate U⁻¹ (conjugate U z) = z
            rw [← conjugate_mul, inv_mul_cancel, conjugate_one]
          right_inv := fun z => by
            change conjugate U (conjugate U⁻¹ z) = z
            rw [← conjugate_mul, mul_inv_cancel, conjugate_one] }
      map_one' := by apply LinearEquiv.ext; intro z; exact conjugate_one z
      map_mul' := by intro U V; apply LinearEquiv.ext; intro z; exact conjugate_mul U V z }
  cone U z hz := by
    change conjugate U z ∈ (P).cone
    rw [unpack_cone, unpack_conjugate]
    exact ((unpack_cone z).mp hz).mul_mul_conjTranspose_same _
  weight U z := by
    change total C L (conjugate U z) = _
    have hu : U.valᴴ * U.val = 1 := U.property.1
    rw [total_trace, total_trace, unpack_conjugate, Matrix.trace_mul_cycle, hu, Matrix.one_mul]

local notation "𝟙" => AffineMap.const ℝ E (1 : ℝ)

/-- Every two local rotations are implemented by one change on all tables,
including those of entangled states. Product tensors span the entire space. -/
theorem local_changes (hint : (interior S).Nonempty) :
    LocalChanges C L hint action rotate := by
  intro A B
  obtain ⟨U,V,hU,hV,hrot⟩ := PairLocal.exists_unitary_of_rotations
    (show A.val ∈ rotationsThree from A.property) (show B.val ∈ rotationsThree from B.property)
  let W : H := ⟨U ⊗ₖ V, Matrix.mem_unitaryGroup_iff'.mpr (by
    change (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU, hV,
      Matrix.one_kronecker_one])⟩
  let T := TensorProduct.map (liftChange C hint rotate A) (liftChange C hint rotate B)
  let f := (L).table ∘ₗ (action.act W).toLinearMap
  let g := T ∘ₗ (L).table
  suffices h : f = g from ⟨W, fun z => DFunLike.congr_fun h z⟩
  apply product_ext C L hint
  intro a b z hz
  let F := bitEquiv C hint
  have hb (x) : (C).coords (F.symm (1, x)) = (1, x) := F.apply_symm_apply _
  have hl (r : G) (x) :
      (C).coords (liftChange C hint rotate r (F.symm (1, x))) = (1, rotate r x) := by
    change F (F.symm (((C).coords (F.symm (1, x))).1, rotate r ((C).coords (F.symm (1, x))).2)) = _
    rw [F.apply_symm_apply, hb]
  let y := kronEquiv 2 2 (g z)
  have hy : (L).table y = liftChange C hint rotate A (F.symm (1,a)) ⊗ₜ[ℝ]
      liftChange C hint rotate B (F.symm (1,b)) := by
    change (kronEquiv 2 2).symm (kronEquiv 2 2 (T ((L).table z))) = _
    rw [LinearEquiv.symm_apply_apply, hz, TensorProduct.map_tmul]
  have he : action.act W z = y := by
    apply (pairEquiv C L K hint).injective
    rw [pairEquiv_apply, pairEquiv_apply, action.weight]
    apply Prod.ext
    · change pairOdds C L z 𝟙 𝟙 = pairOdds C L y 𝟙 𝟙
      rw [pairOdds_product C L (hb a) (hb b) hz, pairOdds_product C L (hl A a) (hl B b) hy]
      rfl
    · change pairTriple C L K (conjugate W z) = pairTriple C L K y
      rw [triple_bloch, unpack_conjugate, pairTriple_product C L K (hl A a) (hl B b) hy]
      change blochPair ((U ⊗ₖ V) * unpack z * (U ⊗ₖ V)ᴴ) =
        (labels (rotate A a), labels (rotate B b),
          vecMulVec (labels (rotate A a)) (labels (rotate B b)))
      rw [hrot _ (unpack_hermitian z), ← triple_bloch, pairTriple_product C L K (hb a) (hb b) hz,
        rotate_apply, rotate_apply]
      simp [Turns.localPair, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  change (L).table (action.act W z) = g z
  rw [he]
  exact (kronEquiv 2 2).symm_apply_apply _

theorem rotate_cont (x : E) : Continuous fun A : G => rotate A x := by
  change Continuous fun A : G => labels.symm (A.val *ᵥ labels x)
  exact labels.symm.toLinearMap.continuous_of_finiteDimensional.comp
    (continuous_subtype_val.matrix_mulVec continuous_const)

theorem rotate_stable (A : G) : rotate A '' S ⊆ S := by
  rintro _ ⟨x,hx,rfl⟩
  have h : labels x ∈ unitBall 2 := labels_ball ▸ mem_image_of_mem labels hx
  have ht : labels (rotate A x) ∈ unitBall 2 := by
    change labels (rotate A x) ⬝ᵥ labels (rotate A x) ≤ 1
    rw [rotate_apply, orthogonal_dotProduct (rotations_bitGroup.orthogonal _ A.property)]
    exact h
  rw [← labels_ball] at ht
  exact (labels.injective.mem_set_image).mp ht

open QubitFromModel

/-- The family of complex matrix cones, with the same chart, table and
changes in every field of the model. -/
def model : Model rotate S quantumSystem H := by
  have hd : 2 ≤ Module.finrank ℝ E := by rw [finrank_euclideanSpace_fin]; decide
  have h := (AffineBit.ball_symmetry_hypotheses hd).2.2.2
  have hi := h.2.2.1
  exact ⟨rotate_cont, h.1, h.2.1, hi, rotate_stable, rotate_paths, h.2.2.2.2.2.2,
    fun a b _ _ => quantumTables a b, fun m _ => quantumFace m, blochChart, positive,
    shared, action, local_changes hi⟩

/-- The bit, count, mismatch face and pair action can all hold together. -/
theorem quantum_model_meets_hypotheses : Nonempty (Model rotate S quantumSystem H) :=
  ⟨model⟩

/-- In the original Pauli labels this model gives exactly the usual
two-qubit states, including entangled ones. -/
theorem pairStates_eq : pairStates C L K = qubitPairs := by
  ext ω
  constructor
  · rintro ⟨x,⟨hx,ht⟩,rfl⟩
    rw [unpack_cone] at hx
    rw [total_trace] at ht
    refine ⟨unpack x, ⟨hx, Complex.ext ht ?_⟩, (triple_bloch x).symm⟩
    simpa using (Complex.le_def.mp hx.trace_nonneg).2.symm
  · rintro ⟨X,⟨hx,ht⟩,rfl⟩
    refine ⟨pack X hx.isHermitian, ⟨?_, ?_⟩, ?_⟩
    · simpa [unpack_cone]
    · rw [total_trace, unpack_pack, ht, Complex.one_re]
    · rw [triple_bloch, unpack_pack]

end
end FromAxioms.QuantumSystems
