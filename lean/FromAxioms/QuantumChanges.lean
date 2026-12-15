import FromAxioms.PairFromModel

/-!
# The two additional operational hypotheses for the quantum pair

The image of the weighted action consists of unitary conjugations in Pauli
coordinates. A unitary preserving a two-level face has an invariant block.
Using the identity on the omitted levels gives the required extension.
-/

namespace FromAxioms.QuantumChanges
open Matrix ThreeDimensions Turns TwoBits PairTables Set PairFromModel SwapCnot
open QuantumReadings QuantumSystems QuantumCone BitCoords Universal
open scoped ComplexOrder
noncomputable section

local notation "I₂" => Fin 2 × Fin 2
local notation "M" => Matrix I₂ I₂ ℂ
local notation "C" => blochChart
local notation "L" => quantumTables 2 2
local notation "K" => labels.toAffineEquiv
local notation "D" => pairGroup C L K model.inside action
local notation "p" => pole 2
local notation "o" => ((0 : Fin 2), (0 : Fin 2))

abbrev rep := pairRepresentation C L K model.inside action

theorem rep_apply (U : Matrix.unitaryGroup I₂ ℂ) (X : M) (hx : X.IsHermitian)
    (ht : X.trace = 1) :
    rep U (blochPair X) = blochPair (U.val * X * U.valᴴ) := by
  have hw : total C L (pack X hx) = 1 := by rw [total_trace, unpack_pack, ht, Complex.one_re]
  have he := onTriples_apply C L K model.inside action U hw
  change rep U _ = pairTriple C L K (conjugate U (pack X hx)) at he
  rwa [triple_bloch, triple_bloch, unpack_conjugate, unpack_pack] at he

theorem linear_iff {g : Pair 2 →ₗ[ℝ] Pair 2} :
    g ∈ linearMaps D ↔ ∃ U : M, Uᴴ * U = 1 ∧
      ∀ X : M, X.IsHermitian → X.trace = 1 → g (blochPair X) = blochPair (U * X * Uᴴ) := by
  constructor
  · rintro ⟨T,⟨U,rfl⟩,ht⟩
    refine ⟨U.val, Matrix.mem_unitaryGroup_iff'.mp U.property, fun X hx htr => ?_⟩
    exact (congrFun ht _).symm.trans (rep_apply U X hx htr)
  · rintro ⟨U,hu,hg⟩
    let u : Matrix.unitaryGroup I₂ ℂ := ⟨U, Matrix.mem_unitaryGroup_iff'.mpr hu⟩
    refine ⟨rep u,⟨u,rfl⟩,funext fun w => ?_⟩
    obtain ⟨X,hx,ht,rfl⟩ := PairPauli.exists_blochPair_eq w
    exact (rep_apply u X hx ht).trans (hg X hx ht).symm

theorem corner (X : M) (ht : X.trace = 1) :
    weight (blochPair X) p p = 4 * (X o o).re := by
  have h := congrArg Complex.re ht
  simp [weight, pole_dotProduct, mulVec_pole, blochPair, blochLeft, blochRight,
    blochCorr, expect, ThreeDimensions.pauli, Qubit.σz, Matrix.trace, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two] at h ⊢
  linarith

def basisState (i : I₂) : M := ketbra (Pi.single i 1) (Pi.single i 1)

theorem basis_trace (i) : (basisState i).trace = 1 := by simp [basisState, ketbra_trace]

theorem basis_pos (i) : (basisState i).PosSemidef := ketbra_posSemidef _

theorem conj_basis (U : M) (i) :
    U * basisState i * Uᴴ = ketbra (U *ᵥ Pi.single i 1) (U *ᵥ Pi.single i 1) := by
  simp only [basisState, ketbra, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

theorem quantum_reaches : Reaches qubitPairs D := by
  have he : blochPair (basisState o) = prodState p p := by
    apply sure00_unique (weight_nonneg_of_products qubitPairs_products)
      (show blochPair (basisState o) ∈ qubitPairs from
        ⟨_,⟨basis_pos _,basis_trace _⟩,rfl⟩)
    rw [corner _ (basis_trace _)]
    simp [basisState, ketbra_apply]
  intro w hw
  obtain ⟨ψ,hψ,rfl⟩ := PairLocal.extremePoints_qubitPairs hw
  obtain ⟨U,hu,heq⟩ := PairLocal.exists_unitary_mulVec hψ
  let u : Matrix.unitaryGroup I₂ ℂ := ⟨U, Matrix.mem_unitaryGroup_iff'.mpr hu⟩
  refine ⟨rep u, ⟨u,rfl⟩, ?_⟩
  rw [← he, rep_apply u _ (basis_pos _).isHermitian (basis_trace _), conj_basis]
  rw [show u.val = U from rfl, heq]

theorem opposite (X : M) (ht : X.trace = 1) :
    weight (blochPair X) (-p) (-p) = 4 * (X (1,1) (1,1)).re := by
  simp only [weight, neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg]
  have h := congrArg Complex.re ht
  simp [pole_dotProduct, mulVec_pole, blochPair, blochLeft, blochRight,
    blochCorr, expect, ThreeDimensions.pauli, Qubit.σz, Matrix.trace, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two] at h ⊢
  linarith

/-- Keep the columns in the smaller face and use identity columns elsewhere. -/
def extend (J : Set (I₂)) [DecidablePred (· ∈ J)] (U : M) : M :=
  Matrix.of fun i j => if j ∈ J then (1 : M) i j else U i j

variable {J : Set (I₂)} [DecidablePred (· ∈ J)] {U X : M}

theorem extend_unitary (hu : Uᴴ * U = 1) (hz : ∀ i ∈ J, ∀ j ∉ J, U i j = 0) :
    (extend J U)ᴴ * extend J U = 1 := by
  ext i j
  by_cases hi : i ∈ J <;> by_cases hj : j ∈ J
  · simp [extend, Matrix.mul_apply, Matrix.one_apply, hi, hj, eq_comm]
  · have h : i ≠ j := by rintro rfl; contradiction
    simp [extend, Matrix.mul_apply, Matrix.one_apply, hi, hj, hz i hi j hj, h]
  · have h : i ≠ j := by rintro rfl; contradiction
    simp [extend, Matrix.mul_apply, Matrix.one_apply, hi, hj, hz j hj i hi, h]
  · simpa [extend, Matrix.mul_apply, hi, hj] using congrArg (fun T : M => T i j) hu

theorem extend_agrees (hx : X.PosSemidef) (hz : ∀ i ∈ J, X i i = 0) :
    extend J U * X * (extend J U)ᴴ = U * X * Uᴴ := by
  have he : extend J U * X = U * X := by
    ext i j
    simp only [Matrix.mul_apply, extend, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · rw [posSemidef_row_eq_zero hx (hz _ h) j, mul_zero, mul_zero]
    · rfl
  have h := congrArg Matrix.conjTranspose he
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hx.isHermitian.eq] at h
  rw [he, Matrix.mul_assoc, h, Matrix.mul_assoc]

theorem extend_keeps_corner (ho : o ∈ J) (hz : ∀ i ∈ J, ∀ j ∉ J, U i j = 0) :
    (extend J U * X * (extend J U)ᴴ) o o = X o o := by
  have row (j) : extend J U o j = (1 : M) o j := by
    by_cases hj : j ∈ J
    · simp [extend, hj]
    have h : o ≠ j := by rintro rfl; contradiction
    simp [extend, hj, hz _ ho _ hj, h]
  simp [Matrix.mul_apply, Matrix.one_apply, row]

theorem twoFace_support {a : Coord 2 → ℝ} {k : I₂}
    (ha : ∀ Y : M, Y.trace = 1 → weight (blochPair Y) a (-p) = 4 * (Y k k).re)
    (hx : X.PosSemidef) (ht : X.trace = 1) :
    blochPair X ∈ twoFace qubitPairs a ↔ ∀ i ∈ ({o,k} : Set (I₂)), X i i = 0 := by
  have hm : blochPair X ∈ qubitPairs := ⟨_,⟨hx,ht⟩,rfl⟩
  simp only [twoFace, never00, mem_ofPred_eq, hm, true_and, corner X ht, ha X ht,
    mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨h0,hk⟩ i (rfl|rfl)
    · exact posSemidef_diag_eq_zero hx (by linarith)
    · exact posSemidef_diag_eq_zero hx (by linarith)
  · intro h
    rw [h o (Or.inl rfl), h k (Or.inr rfl)]
    simp

theorem quantum_extends : Extends qubitPairs (linearMaps D) := by
  classical
  intro a ha g hg hf
  obtain ⟨k,hk⟩ : ∃ k : I₂, ∀ X : M, X.trace = 1 →
      weight (blochPair X) a (-p) = 4 * (X k k).re := by
    rcases ha with rfl | rfl
    · exact ⟨(0,1),weight_blochPair_01⟩
    · exact ⟨(1,1),opposite⟩
  let J : Set (I₂) := {o,k}
  obtain ⟨U,hu,he⟩ := linear_iff.mp hg
  have hz : ∀ i ∈ J, ∀ j ∉ J, U i j = 0 := by
    intro i hi j hj
    have h : blochPair (basisState j) ∈ twoFace qubitPairs a := by
      apply (twoFace_support hk (basis_pos j) (basis_trace j)).mpr
      intro l hl
      have hne : l ≠ j := by rintro rfl; contradiction
      simp [basisState, ketbra_apply, hne]
    have h' := hf.subset (mem_image_of_mem g h)
    rw [he _ (basis_pos j).isHermitian (basis_trace j)] at h'
    obtain ⟨hpos,htr,-⟩ := Capacity.unitary_keeps_states U _ hu (basis_pos j) (basis_trace j)
    have hm := (twoFace_support hk hpos htr).mp h' i hi
    rw [conj_basis, ketbra_apply, mulVec_single_one] at hm
    simpa using hm
  have hv := extend_unitary hu hz
  obtain ⟨f,hf',-⟩ := PairPauli.blochPair_conj hv
  refine ⟨f,linear_iff.mpr ⟨_,hv,fun X hx _ => (hf' X hx).symm⟩,?_,?_⟩
  · rintro _ ⟨⟨X,⟨hx,ht⟩,rfl⟩,h0⟩
    rw [← hf' _ hx.isHermitian]
    obtain ⟨hpos,htr,-⟩ := Capacity.unitary_keeps_states _ X hv hx ht
    refine ⟨⟨_,⟨hpos,htr⟩,rfl⟩,?_⟩
    rw [corner _ htr, extend_keeps_corner (show o ∈ J by simp [J]) hz, ← corner X ht]
    exact h0
  · rintro _ ⟨⟨⟨X,⟨hx,ht⟩,rfl⟩,h0⟩,h1⟩
    have h := (twoFace_support hk hx ht).mp ⟨⟨⟨_,⟨hx,ht⟩,rfl⟩,h0⟩,h1⟩
    rw [← hf' _ hx.isHermitian, extend_agrees hx h, he _ hx.isHermitian ht]

theorem quantum_pair_inputs :
    Extends (pairStates C L K) (linearMaps D) ∧ Reaches (pairStates C L K) D := by
  rw [pairStates_eq]
  exact ⟨quantum_extends, quantum_reaches⟩

end
end FromAxioms.QuantumChanges
