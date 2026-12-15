import FromAxioms.PairWigner
import FromAxioms.PairFromModel
import FromAxioms.UnitaryActions

/-!
# The interaction supplied by a classical controlled flip

In either pair chart Wigner's theorem gives a unitary U, possibly with
transposition. The four diagonal projectors determine the conjugation
of the observable 1 ⊗ Z by U. The result is Z ⊗ Z. This produces all the
interaction gates from one local rotation and the controlled flip.
-/

namespace FromAxioms.PairGates
open Matrix ThreeDimensions TwoBits Turns PairPauli PairFromModel PairWigner
open KadisonWigner StateAutomorphisms UnitaryActions TwoQubitGroup
open scoped ComplexOrder Kronecker
open Complex (I)
noncomputable section

abbrev Change := Pair 2 ≃ᵃ[ℝ] Pair 2
abbrev Q := Matrix (Fin 2) (Fin 2) ℂ
local notation "Z" => Qubit.σz
local notation "IZ" => ((1 : Q) ⊗ₖ Z)
local notation "ZZ" => (Z ⊗ₖ Z)
local notation "p" => pole 2
local notation "F" => aboutPole (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ)

def Orientation (J : Chart) : Prop :=
  J = LinearEquiv.refl ℝ _ ∨ J = PairStates.mEquiv

def LocalRotations (D : Changes) : Prop :=
  ∀ A ∈ rotationsThree, ∀ B ∈ rotationsThree, ∃ T ∈ D, ∀ w, T w = localPair A B w

def point (J : Chart) (A : Mat) := J.symm (blochPair A)

def Runs (J : Chart) (T : Change) (f : Mat → Mat) : Prop :=
  ∀ A ∈ densities Index, T (point J A) = point J (f A)

def available (D : Changes) (J : Chart) : Submonoid Mat where
  carrier := {U | Uᴴ * U = 1 ∧ ∃ T ∈ D, Runs J T (conjN U)}
  one_mem' := ⟨by simp, 1, D.one_mem, fun A _ => by rw [conjN_one]; rfl⟩
  mul_mem' := by
    rintro U V ⟨hu,T,hT,he⟩ ⟨hv,R,hR,hr⟩
    refine ⟨unitary_mul hu hv, T * R, D.mul_mem hT hR, fun A ha => ?_⟩
    change T (R (point _ _)) = _
    rw [hr _ ha, he _ (conj_mem hv ha), conjN_mul]

variable {D : Changes} {J : Chart} {S : Set (Pair 2)}

theorem point_inj {A B : Mat} (ha : A ∈ densities Index) (hb : B ∈ densities Index)
    (he : point J A = point J B) : A = B :=
  eq_of_blochPair_eq ha.1.isHermitian hb.1.isHermitian (ha.2.trans hb.2.symm)
    (J.symm.injective he)

theorem classified (hj : ⇑J '' S = qubitPairs)
    {T : Change} (ht : ⇑T '' S = S) :
    ∃ U : Mat, Uᴴ * U = 1 ∧
      (Runs J T (conjN U) ∨ Runs J T (fun A => conjN U Aᵀ)) := by
  obtain ⟨U,hu,h⟩ := pair_wigner hj (g := T.toAffineMap) ht
  refine ⟨U, hu, ?_⟩
  rcases h with h | h
  · left
    intro A ha
    exact (J.eq_symm_apply).mpr (h A ha.1.isHermitian ha.2)
  · right
    intro A ha
    exact (J.eq_symm_apply).mpr (h A ha.1.isHermitian ha.2)

theorem local_mem (ho : Orientation J) (hl : LocalRotations D)
    {U V : Q} (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) : U ⊗ₖ V ∈ available D J := by
  refine ⟨?_, ?_⟩
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul, hu, hv, one_kronecker_one]
  obtain ⟨A,ha,B,hb,he⟩ := PairLocal.blochPair_local hu hv
  rcases ho with rfl | rfl
  · obtain ⟨T,ht,hT⟩ := hl A ha B hb
    refine ⟨T,ht,fun X hx => ?_⟩
    exact (hT _).trans (he X hx.1.isHermitian).symm
  · obtain ⟨T,ht,hT⟩ := hl A ha _ (PairStates.FBF_mem hb)
    refine ⟨T,ht,fun X hx => ?_⟩
    rw [hT, point, point, conjN_apply, he X hx.1.isHermitian]
    change localPair _ _ (localPair 1 F _) = localPair 1 F (localPair A B _)
    rw [PairStates.localPair_comp, PairStates.localPair_comp, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc (F * B), PairStates.F_mul, Matrix.mul_one]

/-- Each computational bit is read as one of the two poles. -/
def sign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

theorem sign_cases (i : Fin 2) : sign i = 1 ∨ sign i = -1 := by
  unfold sign; split <;> simp

theorem pole_rule (i : Fin 2) : ruleMatrix (yes (sign i • p)) = basisP i := by
  rw [basisP_eq]
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [ruleMatrix, yes, pole, ThreeDimensions.pauli, Qubit.σz,
      Fintype.sum_sum_type, sign, Matrix.single_apply]

theorem point_basis (ho : Orientation J) (i j : Fin 2) :
    point J (basisP (i,j)) = SwapCnot.prodState (sign i • p) (sign j • p) := by
  have h : basisP (i,j) = ruleMatrix (yes (sign i • p)) ⊗ₖ
      ruleMatrix (yes (sign j • p)) := by
    rw [pole_rule, pole_rule, basisP_eq, basisP_eq, basisP_eq]
    ext ⟨a,b⟩ ⟨c,d⟩
    simp [Matrix.single_apply, Prod.mk.injEq]
    split_ifs <;> simp_all <;> grind
  rw [point, h, blochPair_product]
  rcases ho with rfl | rfl
  · rfl
  · change localPair 1 F (SwapCnot.prodState (sign i • p) (sign j • p)) = _
    rw [SwapCnot.product_turn, one_mulVec, Matrix.mulVec_smul, aboutPole_mulVec_pole]

def flip (x : Index) : Index := (x.1, x.2 + x.1)

theorem cnot_exists (ho : Orientation J) (hs : PairLength.SwapAndCnot (linearMaps D)) :
    ∃ T ∈ D, ∀ i, T (point J (basisP i)) = point J (basisP (flip i)) := by
  obtain ⟨g, ⟨T,ht,he⟩, hg⟩ := hs.2
  refine ⟨T, ht, ?_⟩
  rintro ⟨i,j⟩
  have h : sign (j + i) = sign i * sign j := by
    fin_cases i <;> fin_cases j <;> norm_num [sign, show (1 : Fin 2) + 1 = 0 by decide]
  rw [congrFun he, point_basis ho, flip, point_basis ho, h]
  exact hg _ _ (sign_cases i) (sign_cases j)

theorem basis_mem (i : Index) : basisP i ∈ densities Index :=
  ketbra_mem (by simp)

theorem flip_observable {U : Mat} (h : ∀ i, conjN U (basisP i) = basisP (flip i)) :
    conjN U IZ = ZZ := by
  have hi : IZ = basisP (0,0) - basisP (0,1) + basisP (1,0) - basisP (1,1) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [basisP_eq, Matrix.single_apply, Qubit.σz, Matrix.one_apply]
  rw [hi, map_sub, map_add, map_sub, h, h, h, h]
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [basisP_eq, Matrix.single_apply, Qubit.σz, flip, show (1 : Fin 2) + 1 = 0 by decide]


theorem local_step (ho : Orientation J) (hl : LocalRotations D) (a : Fin 3) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • (I • (Universal.pauli a ⊗ₖ (1 : Q)))) ∈ available D J ∧
    NormedSpace.exp ((t : ℂ) • (I • ((1 : Q) ⊗ₖ Universal.pauli a))) ∈ available D J := by
  have ha : (Universal.pauli a).IsHermitian := Universal.pauli_conjTranspose a
  have hs := Universal.pauli_mul_self a
  have he := exp_unitary ha t
  have hi : (1 : Q)ᴴ * 1 = 1 := by simp
  constructor
  · have h := local_mem ho hl he hi
    rw [exp_involution ha hs, add_kronecker, smul_kronecker, smul_kronecker,
      smul_kronecker, one_kronecker_one] at h
    rw [exp_involution (by rw [IsHermitian, conjTranspose_kronecker, ha.eq, conjTranspose_one])
      (by rw [← mul_kronecker_mul, hs, mul_one, one_kronecker_one])]
    exact h
  · have h := local_mem ho hl hi he
    rw [exp_involution ha hs, kronecker_add, kronecker_smul, kronecker_smul,
      kronecker_smul, one_kronecker_one] at h
    rw [exp_involution (by rw [IsHermitian, conjTranspose_kronecker, ha.eq, conjTranspose_one])
      (by rw [← mul_kronecker_mul, hs, mul_one, one_kronecker_one])]
    exact h

theorem available_adj {V : Mat} (hv : V ∈ available D J) : Vᴴ ∈ available D J := by
  obtain ⟨hu, T, ht, h⟩ := hv
  refine ⟨adj_unitary hu, T⁻¹, D.inv_mem ht, fun A ha => ?_⟩
  apply T.injective
  change T (T.symm _) = _
  rw [T.apply_symm_apply, h _ (conj_mem (adj_unitary hu) ha), ← conjN_mul,
    mul_eq_one_comm.mp hu, conjN_one]

theorem transport {T : Change} (ht : T ∈ D) {f : Mat → Mat}
    (hf : Runs J T f) (hs : f '' densities Index = densities Index)
    {V W : Mat} (hv : V ∈ available D J) (hw : Wᴴ * W = 1)
    (he : ∀ A, f (conjN V A) = conjN W (f A)) : W ∈ available D J := by
  obtain ⟨hu,R,hr,hR⟩ := hv
  refine ⟨hw, T * R * T⁻¹, D.mul_mem (D.mul_mem ht hr) (D.inv_mem ht), fun A ha => ?_⟩
  obtain ⟨B,hb,rfl⟩ := (show A ∈ f '' densities Index by rwa [hs])
  change T (R (T.symm (point J (f B)))) = _
  rw [← hf B hb, T.symm_apply_apply, hR B hb, hf _ (conj_mem hu hb), he]

theorem move_gate {T : Change} (ht : T ∈ D) {U V : Mat} (hu : Uᴴ * U = 1)
    (hg : Runs J T (conjN U) ∨ Runs J T (fun A => conjN U Aᵀ))
    (hv : V ∈ available D J) (hs : Vᵀ = V) : conjN U V ∈ available D J := by
  have hm : (conjN U V)ᴴ * conjN U V = 1 :=
    unitary_mul (unitary_mul hu hv.1) (adj_unitary hu)
  have he (A : Mat) : conjN U (conjN V A) = conjN (conjN U V) (conjN U A) := by
    rw [conjN_apply U V, conjN_mul (U * V), conjN_inv hu, conjN_mul]
  rcases hg with h | h
  · exact transport ht h (conjN_onto hu) hv hm he
  · have ho : (fun A : Mat => conjN U Aᵀ) '' densities Index = densities Index := by
      rw [show (fun A : Mat => conjN U Aᵀ) = ⇑(conjN U) ∘ (fun A => Aᵀ) from rfl,
        Set.image_comp, transpose_densities, conjN_onto hu]
    refine transport ht h ho (available_adj hv) hm (fun A => ?_)
    rw [← he, conjN_apply Vᴴ, conjTranspose_conjTranspose, transpose_mul,
      transpose_mul, ← conjTranspose_transpose_eq_transpose_conjTranspose, hs,
      ← Matrix.mul_assoc, ← conjN_apply]

/-- Conjugating the local phase rotation by the controlled flip supplies
the full interaction, even if the flip involves transposition. -/
theorem zz_mem (ho : Orientation J) (hj : ⇑J '' S = qubitPairs)
    (hl : LocalRotations D) (hg : ∀ T ∈ D, T '' S = S)
    (hs : PairLength.SwapAndCnot (linearMaps D)) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • (I • ZZ)) ∈ available D J := by
  obtain ⟨T,ht,hT⟩ := cnot_exists ho hs
  obtain ⟨U,hu,h⟩ := classified hj (hg T ht)
  have he (i) : conjN U (basisP i) = basisP (flip i) := by
    apply point_inj (J := J) (conj_mem hu (basis_mem i)) (basis_mem _)
    rcases h with h | h
    · exact (h _ (basis_mem i)).symm.trans (hT i)
    · have e := h _ (basis_mem i)
      dsimp only at e
      rw [show (basisP i)ᵀ = basisP i by simp [basisP_eq]] at e
      exact e.symm.trans (hT i)
  have hv : NormedSpace.exp ((t : ℂ) • (I • IZ)) ∈ available D J := (local_step ho hl 2 t).2
  have hsym : IZᵀ = IZ := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp [transpose_apply, Qubit.σz, one_apply, eq_comm]
    fin_cases b <;> fin_cases d <;> simp
  have h' := move_gate ht hu h hv (by
    rw [← Matrix.exp_transpose, transpose_smul, transpose_smul, hsym])
  rw [← exp_conjugate hu] at h'
  have e : conjN U ((t : ℂ) • (I • IZ)) = (t : ℂ) • (I • ZZ) := by
    rw [← flip_observable he]
    simp only [conjN_apply, Matrix.mul_smul, Matrix.smul_mul]
  rwa [e] at h'

theorem unitary_mem (ho : Orientation J) (hj : ⇑J '' S = qubitPairs)
    (hl : LocalRotations D) (hg : ∀ T ∈ D, T '' S = S)
    (hs : PairLength.SwapAndCnot (linearMaps D)) {U : Mat} (hu : Uᴴ * U = 1) :
    U ∈ available D J := by
  have h : reachable ≤ available D J := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨Y,hy,t,rfl⟩
    rcases hy with (⟨a,rfl⟩ | ⟨a,rfl⟩) | rfl
    · exact (local_step ho hl a t).1
    · exact (local_step ho hl a t).2
    · exact zz_mem ho hj hl hg hs t
  obtain ⟨c,hc,V,hv,rfl⟩ := unitary_eq_phase_smul_reachable hu
  obtain ⟨_,T,ht,hT⟩ := h hv
  refine ⟨hu,T,ht,?_⟩
  rwa [phase_eq hc]

end
end FromAxioms.PairGates

