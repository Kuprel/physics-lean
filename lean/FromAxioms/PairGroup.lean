import FromAxioms.PairGates

/-!
# Reversible changes of a pair

The restriction clause of the subspace principle and locality let a change
of the free bit of a face act on that bit with an arbitrary spectator.
Transposition on both bits would therefore give transposition on just
one. The complex trace of three preparations detects the contradiction.
-/
namespace FromAxioms.PairGroup
open Matrix ThreeDimensions TwoBits Turns PairCenter PairTables PairFromModel PairWigner PairGates
open KadisonWigner StateAutomorphisms UnitaryActions
open scoped Kronecker ComplexOrder
noncomputable section

local notation "P" => basisP (0 : Fin 2)
local notation "B" => densities (Fin 2)

theorem pole_mem : P ∈ B := ketbra_mem (by simp)

theorem product_mem {A C : Q} (ha : A ∈ B) (hc : C ∈ B) :
    A ⊗ₖ C ∈ densities Index :=
  ⟨ha.1.kronecker hc.1, by rw [trace_kronecker, ha.2, hc.2, mul_one]⟩

theorem asymmetric : ∃ X ∈ B, ∃ Y ∈ B,
    (P * X * Y).trace ≠ (Y * X * P).trace := by
  refine ⟨Qubit.ρ 1 0 0, ⟨by rw [Qubit.ρ_posSemidef_iff]; norm_num, Qubit.ρ_trace ..⟩,
    Qubit.ρ 0 1 0, ⟨by rw [Qubit.ρ_posSemidef_iff]; norm_num, Qubit.ρ_trace ..⟩, ?_⟩
  intro e
  rw [trace_mul_cycle _ _ (basisP (0 : Fin 2))] at e
  have h := congrArg Complex.im e
  norm_num [basisP_eq, Matrix.single_apply, Qubit.ρ_eq, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, Complex.div_ofNat_im, Complex.div_ofNat_re] at h

theorem left_trace (A C E : Q) :
    ((A ⊗ₖ P) * (C ⊗ₖ P) * (E ⊗ₖ P)).trace = (A * C * E).trace := by
  have h : P * P = P := by simp [basisP_eq, single_mul_single_same]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, trace_kronecker, h, h, pole_mem.2, mul_one]

theorem right_trace (A C E : Q) :
    ((P ⊗ₖ A) * (P ⊗ₖ C) * (P ⊗ₖ E)).trace = (A * C * E).trace := by
  have h : P * P = P := by simp [basisP_eq, single_mul_single_same]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, trace_kronecker, h, h, pole_mem.2, one_mul]

theorem asymmetric_pair : ∃ X ∈ densities Index, ∃ Y ∈ densities Index, ∃ Z ∈ densities Index,
    (X * Y * Z).trace ≠ (Z * Y * X).trace := by
  obtain ⟨X,hx,Y,hy,he⟩ := asymmetric
  exact ⟨P ⊗ₖ P,product_mem pole_mem pole_mem, X ⊗ₖ P,product_mem hx pole_mem,
    Y ⊗ₖ P,product_mem hy pole_mem, by rwa [left_trace, left_trace]⟩

/-- the subspace conditions on the face with first bit fixed, followed by independent application
of the induced bit operation. This hypothesis names no group of matrices. -/
def Restricts (D : Changes) (J : Chart) : Prop :=
  ∀ T ∈ D, ∀ f : Q → Q, f '' B = B →
    (∀ A ∈ B, T (point J (P ⊗ₖ A)) = point J (P ⊗ₖ f A)) →
    ∃ R ∈ D, ∀ X ∈ B, ∀ A ∈ B, R (point J (X ⊗ₖ A)) = point J (X ⊗ₖ f A)

variable {S : Set (Pair 2)} {D : Changes} {J : Chart}

theorem transpose_not_mem (hj : ⇑J '' S = qubitPairs)
    (hg : ∀ T ∈ D, T '' S = S) (hr : Restricts D J)
    {T : Change} (ht : T ∈ D) (h : Runs J T (fun A => Aᵀ)) : False := by
  have hp : Pᵀ = P := by simp [basisP_eq]
  obtain ⟨R,hR,he⟩ := hr T ht (fun A => Aᵀ) transpose_densities (by
    intro A ha
    rw [h _ (product_mem pole_mem ha)]
    change point J (Pᵀ ⊗ₖ Aᵀ) = _
    rw [hp])
  obtain ⟨U,hu,hU⟩ := classified hj (hg R hR)
  obtain ⟨X,hx,Y,hy,hne⟩ := asymmetric
  apply hne
  rcases hU with hd | ha
  · have eq (A : Q) (ha : A ∈ B) : conjN U (P ⊗ₖ A) = P ⊗ₖ Aᵀ :=
      point_inj (conj_mem hu (product_mem pole_mem ha)) (product_mem pole_mem (trans_mem ha))
        ((hd _ (product_mem pole_mem ha)).symm.trans (he _ pole_mem _ ha))
    rw [← right_trace, ← triple_trace hu, eq _ pole_mem, eq _ hx, eq _ hy,
      right_trace, triple_transpose]
  · have eq (A : Q) (ha' : A ∈ B) : conjN U (A ⊗ₖ P)ᵀ = A ⊗ₖ P := by
      apply point_inj (J := J) (conj_mem hu (trans_mem (product_mem ha' pole_mem)))
        (product_mem ha' pole_mem)
      rw [← ha _ (product_mem ha' pole_mem), he _ ha' _ pole_mem, hp]
    rw [← left_trace, ← eq _ pole_mem, ← eq _ hx, ← eq _ hy, triple_trace hu,
      triple_transpose, left_trace]

/-- Both directions hold on normalized states in the same chart. -/
def Exact (D : Changes) (J : Chart) : Prop :=
  (∀ U : Mat, Uᴴ * U = 1 → U ∈ available D J) ∧
  ∀ T ∈ D, ∃ U : Mat, Uᴴ * U = 1 ∧ Runs J T (conjN U)

theorem pair_group_eq (ho : Orientation J) (hj : ⇑J '' S = qubitPairs)
    (hl : LocalRotations D) (hg : ∀ T ∈ D, T '' S = S)
    (hs : PairLength.SwapAndCnot (linearMaps D)) (hr : Restricts D J) :
    Exact D J := by
  have hall := fun (U : Mat) (hu : Uᴴ * U = 1) => unitary_mem ho hj hl hg hs hu
  refine ⟨hall, fun T ht => ?_⟩
  obtain ⟨U,hu,h⟩ := classified hj (hg T ht)
  rcases h with h | h
  · exact ⟨U,hu,h⟩
  obtain ⟨_,R,hR,he⟩ := hall _ (adj_unitary hu)
  exfalso
  apply transpose_not_mem hj hg hr (D.mul_mem hR ht)
  intro A ha
  change R (T _) = _
  rw [h _ ha]
  exact (he _ (conj_mem hu (trans_mem ha))).trans (by rw [← conjN_mul, hu, conjN_one])

theorem group_of_changes
    (hc : Convex ℝ S) (hn : Nonneg S) (hp : Products S) (hb : SharedIsBit S)
    (hg : ∀ T ∈ D, T '' S = S) (hl : LocalRotations D)
    (he : SwapCnot.Extends S (linearMaps D)) (ht : Reaches S D)
    (hr : ∀ J, Orientation J → ⇑J '' S = qubitPairs → Restricts D J) :
    ∃ J, Orientation J ∧ ⇑J '' S = qubitPairs ∧ Exact D J := by
  obtain ⟨J,ho,hj⟩ := choose_chart (pair_of_changes hc hn hp hb hg hl he ht)
  have hl' : ∀ A ∈ rotationsThree, ∀ C ∈ rotationsThree, localPair A C ∈ linearMaps D := by
    intro A ha C hc'
    obtain ⟨T,hT,h⟩ := hl A ha C hc'
    exact ⟨T,hT,funext h⟩
  have hs := SwapCnot.swapAndCnot_of_extension hn hp (by
    rintro g ⟨T,hT,h⟩
    rw [← h]
    exact hg T hT) hl' he
  exact ⟨J,ho,hj,pair_group_eq ho hj hl hg hs (hr J ho hj)⟩

end
end FromAxioms.PairGroup
