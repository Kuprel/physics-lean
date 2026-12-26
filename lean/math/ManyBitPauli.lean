import math.Universal

/-!
# Local tables for a finite register

Product matrices are indexed directly by strings of bits. The product
of two such matrices and its trace factor site by site. Pauli strings
give dual coordinates on the full complex matrix algebra. Their real
coefficients parametrize the Hermitian part.
-/

namespace Theory.ManyBitPauli
open Matrix Universal
open scoped ComplexOrder
noncomputable section

abbrev Bits (m : ℕ) := Fin m → Fin 2
abbrev Labels (m : ℕ) := Fin m → Fin 4
abbrev Register (m : ℕ) := Matrix (Bits m) (Bits m) ℂ
abbrev BitMat := Matrix (Fin 2) (Fin 2) ℂ

variable {m : ℕ}

def piKron (E : Fin m → BitMat) : Register m :=
  Matrix.of fun x y => ∏ k, E k (x k) (y k)

theorem piKron_apply (E : Fin m → BitMat) (x y : Bits m) :
    piKron E x y = ∏ k, E k (x k) (y k) := rfl

theorem piKron_mul (E F : Fin m → BitMat) :
    piKron E * piKron F = piKron (fun k => E k * F k) := by
  ext x y
  simp only [Matrix.mul_apply, piKron_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => E i (x i) j * F i j (y i))).symm

theorem piKron_trace (E : Fin m → BitMat) :
    (piKron E).trace = ∏ k, (E k).trace := by
  exact (Fintype.prod_sum (fun i j => E i j j)).symm

theorem piKron_star (E : Fin m → BitMat) :
    (piKron E)ᴴ = piKron (fun k => (E k)ᴴ) := by
  ext i j
  simp [piKron_apply, conjTranspose_apply, star_prod]

theorem piKron_one : piKron (fun _ : Fin m => 1) = 1 := by
  ext x y
  rw [piKron_apply, Matrix.one_apply]
  split_ifs with h
  · subst y; simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [Matrix.one_apply, ite_eq_right hk])

def pauliString (s : Labels m) : Register m := piKron (fun k => pauli4 (s k))

theorem string_zero : pauliString (0 : Labels m) = 1 := piKron_one

theorem string_hermitian (s : Labels m) : (pauliString s).IsHermitian := by
  simp only [IsHermitian, pauliString, piKron_star, pauli4_conjTranspose]

theorem string_square (s : Labels m) : pauliString s * pauliString s = 1 := by
  have h (a : Fin 4) : pauli4 a * pauli4 a = 1 := by
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b,rfl⟩
    · rw [pauli4_zero, one_mul]
    · rw [pauli4_succ, pauli_mul_self]
  simp only [pauliString, piKron_mul, h, piKron_one]

theorem pauli4_mul_trace (a b : Fin 4) :
    (pauli4 a * pauli4 b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [pauli4, Qubit.σx, Qubit.σy, Qubit.σz, Matrix.trace_fin_two] <;> norm_num

theorem trace_pauliString_mul (s t : Labels m) :
    (pauliString s * pauliString t).trace = if s = t then (2 : ℂ)^m else 0 := by
  rw [pauliString, pauliString, piKron_mul, piKron_trace]
  split_ifs with h
  · subst t; simp [pauli4_mul_trace]
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [pauli4_mul_trace, ite_eq_right hk])

theorem string_trace (s : Labels m) :
    (pauliString s).trace = if s = 0 then (2 : ℂ)^m else 0 := by
  simpa only [string_zero, mul_one] using trace_pauliString_mul s 0

def synth (m : ℕ) : (Labels m → ℂ) →ₗ[ℂ] Register m where
  toFun c := ∑ s, c s • pauliString s
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [smul_smul, Finset.smul_sum]

theorem synth_trace (c : Labels m → ℂ) (t : Labels m) :
    (synth m c * pauliString t).trace = c t * 2^m := by
  change ((∑ i, c i • pauliString i) * pauliString t).trace = _
  simp [Finset.sum_mul, trace_sum, trace_smul, trace_pauliString_mul]

theorem synth_bijective (m : ℕ) : Function.Bijective (synth m) := by
  have hi : Function.Injective (synth m) := by
    intro c d he
    funext s
    apply mul_right_cancel₀ (show (2 : ℂ)^m ≠ 0 by positivity)
    rw [← synth_trace, ← synth_trace, he]
  have hr : Module.finrank ℂ (Labels m → ℂ) = Module.finrank ℂ (Register m) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_matrix, Module.finrank_self]
    simp [Labels, Bits, ← mul_pow]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hi⟩

theorem expand (A : Register m) :
    A = synth m (fun s => (A * pauliString s).trace / 2^m) := by
  obtain ⟨c, rfl⟩ := (synth_bijective m).2 A
  simp only [synth_trace, mul_div_cancel_right₀ _ (show (2 : ℂ)^m ≠ 0 by positivity)]

theorem local_tomography_many {A : Register m}
    (h : ∀ E : Fin m → BitMat, (∀ k, (E k).IsHermitian) → (A * piKron E).trace = 0) :
    A = 0 := by
  have hz (s : Labels m) : (A * pauliString s).trace = 0 :=
    h _ (fun _ => pauli4_conjTranspose _)
  conv_lhs => rw [expand A]
  simp only [hz, zero_div]
  exact map_zero _

theorem trace_real {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((A * B).trace.re : ℂ) = (A * B).trace := by
  apply Complex.conj_eq_iff_re.mp
  rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, hb.eq, ha.eq, trace_mul_comm]

/-- The entries of a local table include its weight at the all-identity test. -/
def decode (c : Labels m → ℝ) := synth m (fun s => (c s : ℂ) / 2^m)

theorem decode_hermitian (c : Labels m → ℝ) : (decode c).IsHermitian := by
  simp only [IsHermitian, decode, synth, LinearMap.coe_mk, AddHom.coe_mk, conjTranspose_sum,
    conjTranspose_smul, (string_hermitian _).eq, Complex.star_def, map_div₀, map_pow,
    map_ofNat, Complex.conj_ofReal]

theorem decode_read (c : Labels m → ℝ) (s : Labels m) :
    (decode c * pauliString s).trace = c s := by
  rw [decode, synth_trace, div_mul_cancel₀ _ (by positivity)]

theorem decode_trace (c : Labels m → ℝ) : (decode c).trace = c 0 := by
  simpa only [string_zero, mul_one] using decode_read c 0

theorem expand_hermitian {A : Register m} (ha : A.IsHermitian) :
    A = decode (fun s => (A * pauliString s).trace.re) := by
  unfold decode
  simp only [trace_real ha (string_hermitian _)]
  exact expand A

theorem exists_unique_trace_rule_many (c : Labels m → ℝ) (h0 : c 0 = 1) :
    ∃! A : Register m, A.IsHermitian ∧ A.trace = 1 ∧
      ∀ s, (A * pauliString s).trace.re = c s := by
  refine ⟨decode c, ⟨decode_hermitian _, by rw [decode_trace, h0, Complex.ofReal_one],
    fun s => by rw [decode_read, Complex.ofReal_re]⟩, ?_⟩
  rintro B ⟨hb, _, he⟩
  rw [expand_hermitian hb, funext he]

end
end Theory.ManyBitPauli

