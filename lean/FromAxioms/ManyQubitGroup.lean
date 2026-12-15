import FromAxioms.ManyBitPauli
import FromAxioms.GroupFromGenerators

/-!
# Exact unitary generation on a register

Turn a Pauli string with at least two sites into the product of a two-site
string and a shorter string, up to i. A quarter turn implements that
product by conjugation. The resulting one-parameter groups generate the
special unitary group exactly. Only a scalar phase remains.
-/

namespace FromAxioms.ManyQubitGroup
open Matrix Universal TwoQubitGroup ManyBitPauli
open Complex (I)
noncomputable section

variable {m : ℕ}

def sites (s : Labels m) : Finset (Fin m) := Finset.univ.filter (fun i => s i ≠ 0)

@[simp] theorem site_iff {s : Labels m} {i : Fin m} : i ∈ sites s ↔ s i ≠ 0 := by
  simp [sites]

theorem split_letter (u : Fin 4) (hu : u ≠ 0) :
    ∃ a b : Fin 4, a ≠ 0 ∧ b ≠ 0 ∧ pauli4 a * pauli4 b = I • pauli4 u := by
  fin_cases u
  · exact (hu rfl).elim
  · exact ⟨2,3,by decide,by decide,σy_mul_σz⟩
  · exact ⟨3,1,by decide,by decide,σz_mul_σx⟩
  · exact ⟨1,2,by decide,by decide,σx_mul_σy⟩

theorem split_string (s : Labels m) (hs : 1 < (sites s).card) :
    ∃ q r : Labels m, q ≠ 0 ∧ (sites q).card ≤ 2 ∧ r ≠ 0 ∧
      (sites r).card < (sites s).card ∧
      pauliString q * pauliString r = I • pauliString s := by
  obtain ⟨j,k,hj,hk,hjk⟩ := Finset.one_lt_card_iff.mp hs
  obtain ⟨a,b,ha,hb,he⟩ := split_letter (s k) (site_iff.mp hk)
  let q : Labels m := fun l => if l = k then a else if l = j then s j else 0
  let r : Labels m := fun l => if l = k then b else if l = j then 0 else s l
  refine ⟨q,r,?_,?_,?_,?_,?_⟩
  · intro h; exact ha (by simpa [q] using congrFun h k)
  · have h : sites q ⊆ {j,k} := by
      intro l hl
      simp only [site_iff, q] at hl
      split_ifs at hl <;> simp_all
    exact (Finset.card_le_card h).trans (by simp [hjk])
  · intro h; exact hb (by simpa [r] using congrFun h k)
  · apply Finset.card_lt_card
    refine ⟨?_, fun h => ?_⟩
    · intro l hl
      by_cases h : l = k
      · exact h.symm ▸ hk
      by_cases h' : l = j
      · exact h'.symm ▸ hj
      · simpa [r, h, h'] using hl
    · have := h hj
      simp [r, hjk] at this
  · have hm (l : Fin m) :
        pauli4 (q l) * pauli4 (r l) = (if l = k then I else (1 : ℂ)) • pauli4 (s l) := by
      by_cases h : l = k
      · subst l; simpa [q, r] using he
      by_cases h' : l = j
      · subst l; simp [q, r, h, pauli4_zero]
      · simp [q, r, h, h', pauli4_zero]
    rw [pauliString, pauliString, piKron_mul]
    ext x y
    simp only [pauliString, piKron_apply, hm, Matrix.smul_apply, smul_eq_mul,
      Finset.prod_mul_distrib]
    simp

variable {H : Submonoid (Register m)}

/-- A continuous rotation of any Pauli product with one or two active sites. -/
def PairSteps (H : Submonoid (Register m)) : Prop :=
  ∀ s : Labels m, s ≠ 0 → (sites s).card ≤ 2 →
    ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • (I • pauliString s)) ∈ H

theorem turn {q r s : Labels m}
    (he : pauliString q * pauliString r = I • pauliString s)
    (hq : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • (I • pauliString q)) ∈ H)
    (hr : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • (I • pauliString r)) ∈ H)
    (t : ℝ) : NormedSpace.exp ((t : ℂ) • (I • pauliString s)) ∈ H := by
  have hrev := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul, (string_hermitian _).eq, (string_hermitian _).eq,
    conjTranspose_smul, (string_hermitian _).eq, show star I = -I from Complex.conj_I,
    neg_smul, ← he] at hrev
  have hanti : pauliString q * (I • pauliString r) * pauliString q = -(I • pauliString r) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hrev, mul_neg,
      ← Matrix.mul_assoc, string_square, one_mul, smul_neg]
  have h := conj_quarter_turn (string_hermitian q) (string_square q) hanti
  conv_rhs at h =>
    rw [Matrix.smul_mul, Matrix.mul_smul, he, smul_smul I I, Complex.I_mul_I,
      neg_one_smul]
  let U := NormedSpace.exp (((Real.pi / 4 : ℝ) : ℂ) • (I • pauliString q))
  let V := NormedSpace.exp (((-(Real.pi / 4) : ℝ) : ℂ) • (I • pauliString q))
  have huv : U * V = 1 := by
    unfold U V
    rw [← Matrix.exp_add_of_commute _ _
      (((Commute.refl (I • pauliString q)).smul_left _).smul_right _),
      ← add_smul, ← Complex.ofReal_add, add_neg_cancel, Complex.ofReal_zero, zero_smul,
      NormedSpace.exp_zero]
  have hu : IsUnit U := ⟨⟨U,V,huv,mul_eq_one_comm.mp huv⟩,rfl⟩
  have e : U * (((-t : ℝ) : ℂ) • (I • pauliString r)) * V =
      (t : ℂ) • (I • pauliString s) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, h, Complex.ofReal_neg, neg_smul, smul_neg, neg_neg]
  rw [← e, ← inv_eq_right_inv huv, Matrix.exp_conj _ _ hu, inv_eq_right_inv huv]
  exact mul_mem (mul_mem (hq _) (hr _)) (hq _)

theorem pauliString_exp_mem (h : PairSteps H) (s : Labels m) (hs : s ≠ 0) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • (I • pauliString s)) ∈ H := by
  by_cases hsmall : (sites s).card ≤ 2
  · exact h s hs hsmall t
  obtain ⟨q,r,hq,hqc,hr,hrc,he⟩ := split_string s (by omega)
  exact turn he (h q hq hqc) (pauliString_exp_mem h r hr) t
termination_by (sites s).card

theorem special_unitary_of_two_qubit (h : PairSteps H)
    {U : Register m} (hu : Uᴴ * U = 1) (hd : U.det = 1) : U ∈ H := by
  refine GroupFromGenerators.specialUnitary_subset pauliString (0 : Labels m) string_hermitian
    ?_ ?_ ?_ ?_ (pauliString_exp_mem h) U hu hd
  · rw [string_trace, if_pos rfl]; exact pow_ne_zero _ (by norm_num)
  · intro i hi; rw [string_trace, if_neg hi]
  · intro A
    obtain ⟨c, hc⟩ := (synth_bijective m).2 A
    exact ⟨c, hc.symm⟩
  · simp [Labels, Bits, ← mul_pow]

/-- Every unitary is a finite product of the allowed gates up to scalar phase. -/
theorem unitary_of_two_qubit (h : PairSteps H) {U : Register m} (hu : Uᴴ * U = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ V ∈ H, U = c • V := by
  obtain ⟨c,hc,V,⟨hv,hd⟩,he⟩ := GroupFromGenerators.phase hu
  exact ⟨c,hc,V,special_unitary_of_two_qubit h hv hd,he⟩

end
end FromAxioms.ManyQubitGroup

