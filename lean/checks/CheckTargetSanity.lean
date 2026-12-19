import math.Exchange
import math.ZhangYeung

set_option autoImplicit false

/-!
# Small checks on the closed open-problem statements

These tests cover normalizations, witnesses and endpoint conventions.
They do not assert the open conclusions.
-/
namespace CheckTargetSanity
open Theory UnsolvedTargets Filter Set
open scoped Matrix Topology

-- U1. The identity is an allowed decoder at every size.
theorem identity_clifford (n : ℕ) : Magic.clifford (1 : ManyBitPauli.Register n) :=
  ⟨by simp, by simp, fun s => ⟨s, Or.inl (by simp)⟩⟩

-- U2. Any violation must be mixed.
theorem mixed {D : Fin 4 → Type} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    [∀ i, DecidableEq (D i)] (ρ : Mat (RegisterEntropy.Config D))
    (h : ¬ zhangYeung (RegisterEntropy.profile 1 ρ)) :
    ¬ ∃ ψ, ρ = Universal.ketbra ψ ψ := by
  rintro ⟨ψ,rfl⟩
  exact h (ZhangYeung.pure 1 zero_le_one ψ)

-- U3. The diagonal block has the endpoint coefficient one half.
theorem werner_diagonal {d : ℕ} (i : Fin d) :
    wernerTest d (i,i) (i,i) = 1/2 := by
  norm_num [wernerTest, Matrix.one_apply]

-- U5. Adding a face boundary does not produce a syndrome.
theorem closed_boundary {L : ℕ} [NeZero L] (f : Toric.Checks L) :
    Toric.syndrome (Toric.boundary f) = 0 := by
  have cancel (a b c d : Fin 2) : a + b + (c + d) + (a + c) + (b + d) = 0 := by
    revert a b c d
    decide
  funext v
  simpa [Toric.syndrome, Toric.boundary] using
    cancel (f v) (f (v.1,v.2-1)) (f (v.1-1,v.2)) (f (v.1-1,v.2-1))

-- U6. Both endpoints belong to the specified window and lie in opposite phases.
theorem endpoints (h : kitaevSupersymmetry) :
    ∃ E F : ℕ → ℝ, ∃ e : ℝ, 0 < e ∧
      (∀ n, Kitaev.ground (n+3) 0 (E n)) ∧
      (∀ n, Kitaev.ground (n+3) (1/2) (F n)) ∧
      Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧
      Tendsto (fun n => F n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 0) := by
  obtain ⟨c,lo,hi,phase⟩ := h
  obtain ⟨E,e,he,lim,pos,_⟩ := phase 0 (by norm_num)
  obtain ⟨F,f,hf,lim',_,zero⟩ := phase (1/2) (by norm_num)
  rw [zero (by linarith)] at lim'
  exact ⟨E,F,e,pos (by linarith),he,hf,lim,lim'⟩

-- U7. The form-factor hypotheses can hold together. With `ContDiff ℝ ⊤` they could not:
-- `⊤` means analytic, and no analytic function with compact support is nonzero at 0.
theorem smooth_form_factor : ∃ χ : EuclideanSpace ℝ (Fin 3) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ χ 0 ≠ 0 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨b, b.contDiff, b.hasCompactSupport,
    (b.pos_of_mem_ball (Metric.mem_ball_self b.rOut_pos)).ne'⟩

section Depolarizing
open ManyBitPauli
open scoped Kronecker

-- U8. Schumacher's formula. Let Λ X = ∑ A X A* and let Φ = vec 1 = ∑ₓ |x x⟩, the
-- maximally entangled vector before normalization. Then the overlap
-- ⟨Φ|(id ⊗ Λ)(|Φ⟩⟨Φ|)|Φ⟩ is ∑ |tr A|². Normalizing Φ divides both sides by d².
theorem schumacher {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : κ → Matrix ι ι ℂ) :
    let Φ := Matrix.vec (1 : Matrix ι ι ℂ)
    star Φ ⬝ᵥ ((∑ m, ((1 : Matrix ι ι ℂ) ⊗ₖ A m) * Matrix.vecMulVec Φ (star Φ) *
      ((1 : Matrix ι ι ℂ) ⊗ₖ A m)ᴴ) *ᵥ Φ) = ∑ m, ((‖(A m).trace‖ ^ 2 : ℝ) : ℂ) := by
  dsimp only
  have hu (M : Matrix ι ι ℂ) :
      ((1 : Matrix ι ι ℂ) ⊗ₖ M) *ᵥ Matrix.vec (1 : Matrix ι ι ℂ) = Matrix.vec M := by
    rw [← Matrix.vec_mul_eq_mulVec, Matrix.mul_one]
  have ht (M : Matrix ι ι ℂ) :
      star (Matrix.vec (1 : Matrix ι ι ℂ)) ⬝ᵥ Matrix.vec M = M.trace := by
    rw [Matrix.star_vec_dotProduct_vec, Matrix.conjTranspose_one, Matrix.one_mul]
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, hu,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
    Matrix.star_dotProduct (Matrix.vec (A m)) (Matrix.vec 1), ht, Complex.star_def,
    Complex.conj_mul', Complex.ofReal_pow]

-- U8. At q = 0 the identity code (k = n) has fidelity one.
theorem noiseless_identity_code (n : ℕ) : (1 : ℝ) ∈ Depolarizing.fidelity 0 n n := by
  refine ⟨1, 1, fun _ => 1, fun _ => 1, by simp [Depolarizing.tracePreserving],
    by simp [Depolarizing.tracePreserving], ?_⟩
  have key (P : Labels n) : ‖((1 : Register n) * Depolarizing.noise 0 P * 1).trace‖ ^ 2 =
      if P = 0 then ((2 : ℝ) ^ n) ^ 2 else 0 := by
    rw [Matrix.one_mul, Matrix.mul_one, Depolarizing.noise, Matrix.trace_smul, string_trace]
    split_ifs with h
    · subst h
      simp [Depolarizing.weight]
    · simp
  simp only [key, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.univ_unique,
    Finset.sum_singleton]
  field_simp

-- U8. So good holds at q = 0.
theorem good_zero : Depolarizing.good 0 :=
  ⟨1, one_pos, id, fun _ => 1,
    Eventually.of_forall fun n => ⟨by simp, noiseless_identity_code n⟩, tendsto_const_nhds⟩

-- U8. The supremum is taken over a set that contains 0 and lies in [0, 3/4].
theorem depolarizing_set :
    let S := {q : ℝ | q ∈ Icc (0 : ℝ) (3/4) ∧ Depolarizing.good q}
    (depolarizing ↔ sSup S = 1/4) ∧ 0 ∈ S ∧ S ⊆ Icc 0 (3/4) ∧ sSup S ∈ Icc 0 (3/4) := by
  intro S
  have h0 : (0 : ℝ) ∈ S := ⟨left_mem_Icc.2 (by norm_num), good_zero⟩
  have hsub : S ⊆ Icc 0 (3/4) := fun q hq => hq.1
  exact ⟨Iff.rfl, h0, hsub, le_csSup ⟨3/4, fun q hq => (hsub hq).2⟩ h0,
    csSup_le ⟨0, h0⟩ fun q hq => (hsub hq).2⟩

-- U8. For q ∈ [0, 3/4] the n uses form a channel.
theorem pauli_noise_channel {q : ℝ} (hq : q ∈ Icc (0 : ℝ) (3/4)) (n : ℕ) :
    ∑ P : Labels n, (Depolarizing.noise q P)ᴴ * Depolarizing.noise q P = 1 := by
  have w0 (a : Fin 4) : 0 ≤ Depolarizing.weight q a := by
    fin_cases a <;> simp [Depolarizing.weight] <;> linarith [hq.1, hq.2]
  have hs : ∑ a, Depolarizing.weight q a = 1 := by
    simp [Fin.sum_univ_four, Depolarizing.weight]
    ring
  have w1 : ∑ P : Labels n, ∏ l, Depolarizing.weight q (P l) = 1 := by
    calc ∑ P : Labels n, ∏ l, Depolarizing.weight q (P l)
        = ∏ _l : Fin n, ∑ a, Depolarizing.weight q a := (Fintype.prod_sum _).symm
      _ = 1 := by rw [hs, Finset.prod_const_one]
  have each (P : Labels n) : (Depolarizing.noise q P)ᴴ * Depolarizing.noise q P =
      ((∏ l, Depolarizing.weight q (P l) : ℝ) : ℂ) • (1 : Register n) := by
    have hp : 0 ≤ ∏ l, Depolarizing.weight q (P l) := Finset.prod_nonneg fun l _ => w0 _
    rw [Depolarizing.noise, Matrix.conjTranspose_smul, (string_hermitian P).eq,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, string_square, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hp]
  rw [Finset.sum_congr rfl fun P _ => each P, ← Finset.sum_smul, ← Complex.ofReal_sum, w1,
    Complex.ofReal_one, one_smul]

-- U8. Cauchy-Schwarz for the trace.
theorem norm_trace_sq_le {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) :
    ‖A.trace‖ ^ 2 ≤ Fintype.card ι * (Aᴴ * A).trace.re := by
  have h1 : ‖A.trace‖ ≤ ∑ x, ‖A x x‖ := norm_sum_le _ _
  have h2 : (∑ x, ‖A x x‖) ^ 2 ≤ Fintype.card ι * ∑ x, ‖A x x‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun x => ‖A x x‖)
    rwa [Finset.card_univ] at this
  have term (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have h3 : (Aᴴ * A).trace.re = ∑ x, ∑ y, ‖A y x‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, term]
  have h4 : ∑ x, ‖A x x‖ ^ 2 ≤ ∑ x, ∑ y, ‖A y x‖ ^ 2 :=
    Finset.sum_le_sum fun x _ =>
      Finset.single_le_sum (f := fun y => ‖A y x‖ ^ 2) (fun y _ => sq_nonneg _)
        (Finset.mem_univ x)
  calc ‖A.trace‖ ^ 2 ≤ (∑ x, ‖A x x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ Fintype.card ι * ∑ x, ‖A x x‖ ^ 2 := h2
    _ ≤ Fintype.card ι * (Aᴴ * A).trace.re := by
      rw [h3]
      exact mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)

-- U8. For q ∈ [0, 3/4] every attainable fidelity lies in [0, 1].
theorem code_fidelity_mem_Icc {q : ℝ} (hq : q ∈ Icc (0 : ℝ) (3/4)) {n k : ℕ} {F : ℝ}
    (hF : F ∈ Depolarizing.fidelity q n k) : F ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨a, b, E, D, hE, hD, rfl⟩ := hF
  have hE' : ∑ i, (E i)ᴴ * E i = 1 := hE
  have hD' : ∑ j, (D j)ᴴ * D j = 1 := hD
  let A := fun i j (P : Labels n) => D j * Depolarizing.noise q P * E i
  have tp : ∑ i, ∑ j, ∑ P, (A i j P)ᴴ * A i j P = 1 := by
    calc ∑ i, ∑ j, ∑ P, (A i j P)ᴴ * A i j P
        = ∑ i, (E i)ᴴ * (∑ P : Labels n, (Depolarizing.noise q P)ᴴ *
            (∑ j, (D j)ᴴ * D j) * Depolarizing.noise q P) * E i := by
          simp only [A, Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul,
            Matrix.mul_assoc]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = 1 := by
          rw [hD']
          simp only [Matrix.mul_one]
          rw [pauli_noise_channel hq n]
          simp only [Matrix.mul_one]
          exact hE'
  have hd : (Fintype.card (Bits k) : ℝ) = 2 ^ k := by simp [Bits]
  have bound : ∑ i, ∑ j, ∑ P, ‖(A i j P).trace‖ ^ 2 ≤ (2 ^ k) ^ 2 := by
    calc ∑ i, ∑ j, ∑ P, ‖(A i j P).trace‖ ^ 2
        ≤ ∑ i, ∑ j, ∑ P, (2 : ℝ) ^ k * ((A i j P)ᴴ * A i j P).trace.re :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun P _ => by
              rw [← hd]
              exact norm_trace_sq_le _
      _ = (2 : ℝ) ^ k * (∑ i, ∑ j, ∑ P, (A i j P)ᴴ * A i j P).trace.re := by
          simp only [Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
      _ = (2 ^ k) ^ 2 := by
          rw [tp, Matrix.trace_one, Complex.natCast_re, hd]
          ring
  constructor
  · positivity
  · rw [div_le_one (by positivity : (0 : ℝ) < (2 ^ k) ^ 2)]
    exact bound

-- U8. Pauli words are an orthogonal basis: ∑ |tr(X P)|² = 2^n tr(X* X).
theorem pauli_parseval {n : ℕ} (X : Register n) :
    ∑ s, ‖(X * pauliString s).trace‖ ^ 2 = 2 ^ n * (Xᴴ * X).trace.re := by
  have hX : X = ∑ s, ((X * pauliString s).trace / 2 ^ n) • pauliString s := expand X
  have lin (Y : Register n) : (Y * X).trace =
      ∑ s, (X * pauliString s).trace / 2 ^ n * (Y * pauliString s).trace := by
    conv_lhs => rw [hX]
    simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have herm (s : Labels n) : (Xᴴ * pauliString s).trace = star (X * pauliString s).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (string_hermitian s).eq,
      Matrix.trace_mul_comm]
  rw [lin, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [herm, div_mul_eq_mul_div, Complex.star_def, Complex.mul_conj',
    show ((2 : ℂ) ^ n) = ((2 ^ n : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_pow,
    ← Complex.ofReal_div, Complex.ofReal_re]
  field_simp

-- U8. At q = 3/4 every code has fidelity exactly 1/d².
theorem fully_depolarizing {n k : ℕ} {F : ℝ} (hF : F ∈ Depolarizing.fidelity (3/4) n k) :
    F = 1 / (2 ^ k) ^ 2 := by
  obtain ⟨a, b, E, D, hE, hD, rfl⟩ := hF
  have hE' : ∑ i, (E i)ᴴ * E i = 1 := hE
  have hD' : ∑ j, (D j)ᴴ * D j = 1 := hD
  have hw (P : Labels n) : Depolarizing.noise (3/4) P =
      (((1/2 : ℝ) ^ n : ℝ) : ℂ) • pauliString P := by
    have h1 (a : Fin 4) : Depolarizing.weight (3/4) a = (1/2) ^ 2 := by
      fin_cases a <;> simp [Depolarizing.weight] <;> norm_num
    have h2 : ∏ l, Depolarizing.weight (3/4) (P l) = ((1/2 : ℝ) ^ n) ^ 2 := by
      rw [Finset.prod_congr rfl fun l _ => h1 (P l), Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      exact pow_right_comm _ _ _
    rw [Depolarizing.noise, h2, Real.sqrt_sq (by positivity)]
  have term (i : Fin a) (j : Fin b) (P : Labels n) :
      ‖Matrix.trace (D j * Depolarizing.noise (3/4) P * E i)‖ ^ 2 =
        (1/4 : ℝ) ^ n * ‖Matrix.trace (E i * D j * pauliString P)‖ ^ 2 := by
    rw [hw, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, norm_mul, mul_pow,
      Matrix.trace_mul_cycle (D j) (pauliString P) (E i),
      Complex.norm_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) n)]
    congr 1
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hn : (Fintype.card (Bits n) : ℝ) = 2 ^ n := by simp [Bits]
  have num : ∑ i, ∑ j, ∑ P : Labels n,
      ‖Matrix.trace (D j * Depolarizing.noise (3/4) P * E i)‖ ^ 2 = 1 := by
    calc ∑ i, ∑ j, ∑ P : Labels n, ‖Matrix.trace (D j * Depolarizing.noise (3/4) P * E i)‖ ^ 2
        = ∑ i, ∑ j, (1/4 : ℝ) ^ n *
            (2 ^ n * (Matrix.trace ((E i * D j)ᴴ * (E i * D j))).re) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [term]
          rw [← Finset.mul_sum, pauli_parseval]
      _ = (1/2 : ℝ) ^ n * ∑ i, ∑ j, (Matrix.trace ((E i * D j)ᴴ * (E i * D j))).re := by
          simp only [← mul_assoc, ← Finset.mul_sum, ← mul_pow]
          norm_num
      _ = (1/2 : ℝ) ^ n * (Matrix.trace (∑ j, (D j)ᴴ * (∑ i, (E i)ᴴ * E i) * D j)).re := by
          congr 1
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hE']
          simp only [Matrix.mul_one]
          rw [hD', Matrix.trace_one, Complex.natCast_re, hn, ← mul_pow]
          norm_num
  rw [num]

-- U8. So good fails at q = 3/4: the fidelity of k ≥ 1 qubits is at most 1/4.
theorem not_good_three_quarters : ¬ Depolarizing.good (3/4) := by
  rintro ⟨r, hr, k, f, hev, hlim⟩
  have hle : ∀ᶠ n in atTop, f n ≤ 1/4 := by
    filter_upwards [hev, eventually_ge_atTop 1] with n hn h1
    obtain ⟨hk, hf⟩ := hn
    rw [fully_depolarizing hf]
    have hpos : (0 : ℝ) < k n := lt_of_lt_of_le (mul_pos hr (Nat.cast_pos.mpr (by omega))) hk
    have hk1 : 1 ≤ k n := Nat.cast_pos.mp hpos
    have h2 : (2 : ℝ) ≤ 2 ^ k n := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ k n := pow_le_pow_right₀ (by norm_num) hk1
    have h4 : (4 : ℝ) ≤ (2 ^ k n) ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le (by norm_num) h4
  have := le_of_tendsto hlim hle
  norm_num at this

end Depolarizing

-- U9. Deterministic responses require only one hidden value.
theorem deterministic {X Y A B : ℕ} (f : Fin X → Fin A) (g : Fin Y → Fin B) :
    localTable (fun x y a b => if f x = a ∧ g y = b then 1 else 0) :=
  ⟨1,fun _ => 1,fun _ => f,fun _ => g,fun _ => zero_le_one,by simp,by simp⟩

-- U11. A repeated orbital has zero amplitude on the alternating subspace.
theorem exclusion {n : ℕ} {ψ : MooreRead.Word n → ℂ} (h : MooreRead.alternating ψ)
    (x : MooreRead.Word n) (i j : Fin n) (ne : i ≠ j) (eq : x i = x j) : ψ x = 0 :=
  Exchange.pauli_exclusion_many ψ (fun y a b hab => h a b hab y) x i j ne eq

-- U12. The particle-number constraint selects a nonempty sector on every torus.
theorem sector (n : ℕ) : Nonempty (Hubbard.Sector n) := by
  have count : 56 * (n+1)^2 ≤ (Finset.univ : Finset (Hubbard.Mode n)).card := by
    simp only [Finset.card_univ, Hubbard.Mode, Hubbard.Site, Hubbard.side,
      Fintype.card_prod, Fintype.card_fin]
    nlinarith
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq count
  exact ⟨⟨s,hs⟩⟩

-- U13. The hypotheses on f₀ can hold: some test is nonnegative and somewhere positive.
theorem normalizing_test : ∃ f₀ : Test3, (∀ x, 0 ≤ f₀ x) ∧ ∃ x, 0 < f₀ x := by
  let b : ContDiffBump (0 : Space3) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨⟨b, b.contDiff, b.hasCompactSupport, by simp⟩, fun _ => b.nonneg, 0,
    b.pos_of_mem_ball (Metric.mem_ball_self b.rOut_pos)⟩

-- U13. At β = 0 the spins are independent, so every susceptibility is 1.
theorem independent_spins (L : ℕ) : Ising.susceptibility 0 L = 1 := by
  have square (σ : Spins) (i : Fin 3 → ℤ) : spin σ i * spin σ i = 1 := by
    unfold spin; split_ifs <;> norm_num
  have total : (∑ s ∈ (Ising.box L).powerset, (1 : ℝ)) ≠ 0 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.card_pos.2 ⟨∅, Finset.empty_mem_powerset _⟩).ne'
  have origin : (0 : Fin 3 → ℤ) ∈ Ising.box L := by
    simp [Ising.box, Fintype.mem_piFinset]
  have off {x : Fin 3 → ℤ} (hx : x ∈ Ising.box L) (ne : x ≠ 0) :
      Ising.mean 0 L (fun σ => spin σ 0 * spin σ x) = 0 := by
    have num : ∑ s ∈ (Ising.box L).powerset,
        spin (Ising.config s) 0 * spin (Ising.config s) x = 0 := by
      rw [← Finset.insert_erase hx, Finset.sum_powerset_insert (Finset.notMem_erase x _),
        ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun t ht => ?_
      have hxt : x ∉ t := fun h => Finset.notMem_erase x _ (Finset.mem_powerset.1 ht h)
      simp [Ising.config, spin, hxt, ne.symm]
    simp only [Ising.mean, zero_mul, Real.exp_zero, one_mul, num, zero_div]
  have rest : ∑ x ∈ (Ising.box L).erase 0,
      Ising.mean 0 L (fun σ => spin σ 0 * spin σ x) = 0 :=
    Finset.sum_eq_zero fun x hx => off (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)
  rw [Ising.susceptibility, ← Finset.add_sum_erase _ _ origin, rest, add_zero]
  simp only [Ising.mean, zero_mul, Real.exp_zero, one_mul, square]
  exact div_self total

-- U13. Hence 0 lies in the set that defines β_c.
theorem bounded_at_zero :
    (0 : ℝ) ∈ {β : ℝ | 0 ≤ β ∧ BddAbove (range (Ising.susceptibility β))} := by
  refine ⟨le_rfl, 1, ?_⟩
  rintro _ ⟨L, rfl⟩
  simp [independent_spins]

-- U13. Box correlations of an odd number of spins vanish once the box contains them.
-- Hence the odd moments of μ vanish. Since moments determine μ, flipping every spin
-- leaves μ unchanged.
theorem odd_moments {μ : MeasureTheory.Measure Spins} (h : Ising.freeLimit μ)
    (A : Finset (Fin 3 → ℤ)) (odd : Odd A.card) :
    ∫ σ, ∏ x ∈ A, spin σ x ∂μ = 0 := by
  set β := Ising.criticalBeta
  have flip (L : ℕ) (s : Finset (Fin 3 → ℤ)) (x : Fin 3 → ℤ) (hx : x ∈ Ising.box L) :
      spin (Ising.config (Ising.box L \ s)) x = -spin (Ising.config s) x := by
    by_cases h : x ∈ s <;> simp [Ising.config, spin, hx, h]
  have vanish (L : ℕ) (hA : A ⊆ Ising.box L) :
      Ising.mean β L (fun σ => ∏ x ∈ A, spin σ x) = 0 := by
    have bonds (s : Finset (Fin 3 → ℤ)) :
        Ising.bonds L (Ising.config (Ising.box L \ s)) = Ising.bonds L (Ising.config s) := by
      unfold Ising.bonds
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rw [flip L s x hx, flip L s _ h, neg_mul_neg]
      · rfl
    have obs (s : Finset (Fin 3 → ℤ)) : ∏ x ∈ A, spin (Ising.config (Ising.box L \ s)) x =
        -∏ x ∈ A, spin (Ising.config s) x := by
      rw [Finset.prod_congr rfl fun x hx => flip L s x (hA hx), Finset.prod_neg,
        odd.neg_one_pow, neg_one_mul]
    have swap : ∑ s ∈ (Ising.box L).powerset,
        Real.exp (β * Ising.bonds L (Ising.config (Ising.box L \ s))) *
          ∏ x ∈ A, spin (Ising.config (Ising.box L \ s)) x =
        ∑ s ∈ (Ising.box L).powerset,
          Real.exp (β * Ising.bonds L (Ising.config s)) * ∏ x ∈ A, spin (Ising.config s) x :=
      Finset.sum_nbij' (Ising.box L \ ·) (Ising.box L \ ·)
        (fun _ _ => Finset.mem_powerset.2 Finset.sdiff_subset)
        (fun _ _ => Finset.mem_powerset.2 Finset.sdiff_subset)
        (fun _ hs => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hs))
        (fun _ hs => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hs)) (fun _ _ => rfl)
    simp only [bonds, obs, mul_neg, Finset.sum_neg_distrib] at swap
    simp only [Ising.mean]
    rw [show ∑ s ∈ (Ising.box L).powerset,
        Real.exp (β * Ising.bonds L (Ising.config s)) * ∏ x ∈ A, spin (Ising.config s) x = 0 by
      linarith, zero_div]
  have large : ∀ᶠ L in atTop, A ⊆ Ising.box L := by
    refine eventually_atTop.2 ⟨∑ x ∈ A, ∑ j, (x j).natAbs, fun L hL x hx => ?_⟩
    simp only [Ising.box, Fintype.mem_piFinset, Finset.mem_Icc]
    intro j
    have inner : (x j).natAbs ≤ ∑ i, (x i).natAbs :=
      Finset.single_le_sum (f := fun i => (x i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    have outer : ∑ i, (x i).natAbs ≤ ∑ y ∈ A, ∑ i, (y i).natAbs :=
      Finset.single_le_sum (f := fun y => ∑ i, (y i).natAbs) (fun _ _ => Nat.zero_le _) hx
    omega
  exact tendsto_nhds_unique (h A)
    (tendsto_const_nhds.congr' (large.mono fun L hL => (vanish L hL).symm))

-- U13. Covariance with Δ > 0 forces the one-point function to vanish, so the limit field
-- is centered.
theorem one_point_vanishes {Δ : ℝ} {C : (n : ℕ) → (Fin n → Space3) → ℝ}
    (h : spinCovariance Δ C) (pos : 0 < Δ) (x : Fin 1 → Space3) : C 1 x = 0 := by
  have key := h 1 x x (fun _ => 2) (Function.injective_of_subsingleton x) (fun _ => two_pos)
    (fun i j => by simp [Subsingleton.elim i j])
  rw [Fin.prod_univ_one] at key
  by_contra ne
  have : (2 : ℝ) ^ Δ = 1 := mul_right_cancel₀ ne (by rw [one_mul]; exact key.symm)
  linarith [Real.one_lt_rpow one_lt_two pos]

-- U13. The non-Gaussian clause fails exactly when every F f has a centered Gaussian law,
-- that is, by linearity, when F is a centered Gaussian field.
open MeasureTheory ProbabilityTheory in
theorem gaussian_iff (F : ℝ → (Test3 →L[ℝ] ℝ)) (meas : ∀ f, Measurable fun t => F t f) :
    (¬ ∃ f, ∫ t, Complex.exp (Complex.I * (F t f : ℂ)) ∂((volume : Measure ℝ).restrict (Icc 0 1)) ≠
      (Real.exp (-(∫ t, F t f ^ 2 ∂((volume : Measure ℝ).restrict (Icc 0 1))) / 2) : ℂ)) ↔
    ∀ f, ∃ v : NNReal,
      ((volume : Measure ℝ).restrict (Icc 0 1)).map (fun t => F t f) = gaussianReal 0 v := by
  set ν := (volume : Measure ℝ).restrict (Icc 0 1) with hν
  have : IsProbabilityMeasure ν := ⟨by simp [hν, Real.volume_Icc]⟩
  have scale (f : Test3) (s t : ℝ) : F t (s • f) = s * F t f := by rw [map_smul, smul_eq_mul]
  have char (f : Test3) (s : ℝ) : charFun (ν.map fun t => F t f) s =
      ∫ t, Complex.exp (Complex.I * (F t (s • f) : ℂ)) ∂ν := by
    rw [charFun_apply_real, integral_map (meas f).aemeasurable (by fun_prop)]
    congr 1
    funext t
    rw [scale]
    push_cast
    ring_nf
  simp only [not_exists, not_not]
  constructor
  · intro h f
    have : IsProbabilityMeasure (ν.map fun t => F t f) :=
      Measure.isProbabilityMeasure_map (meas f).aemeasurable
    by_cases sq : Integrable (fun t => F t f ^ 2) ν
    · obtain ⟨v, hv⟩ : ∃ v : NNReal, (v : ℝ) = ∫ t, F t f ^ 2 ∂ν :=
        ⟨⟨_, integral_nonneg fun t => sq_nonneg _⟩, rfl⟩
      refine ⟨v, Measure.ext_of_charFun (funext fun s => ?_)⟩
      have var : ∫ t, F t (s • f) ^ 2 ∂ν = s ^ 2 * v := by
        rw [hv, ← integral_const_mul]
        congr 1
        funext t
        rw [scale]
        ring
      rw [char, h, charFun_gaussianReal, var, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    · refine ⟨0, Measure.ext_of_charFun (funext fun s => ?_)⟩
      have var : ∫ t, F t (s • f) ^ 2 ∂ν = 0 := by
        by_cases hs : s = 0
        · simp [hs]
        · apply integral_undef
          intro hi
          apply sq
          refine (hi.const_mul (s⁻¹ ^ 2)).congr (Eventually.of_forall fun t => ?_)
          simp only [scale]
          field_simp
      rw [char, h, charFun_gaussianReal, var]
      simp
  · intro law f
    obtain ⟨v, hv⟩ := law f
    have second : ∫ t, F t f ^ 2 ∂ν = v := by
      have h := variance_of_integral_eq_zero (μ := gaussianReal 0 v) (X := fun x : ℝ => x)
        measurable_id'.aemeasurable (by simp)
      rw [variance_fun_id_gaussianReal, ← hv,
        integral_map (meas f).aemeasurable (by fun_prop)] at h
      exact h.symm
    have first := char f 1
    rw [hv, charFun_gaussianReal, one_smul] at first
    rw [← first, second, Complex.ofReal_exp]
    congr 1
    push_cast
    ring

-- U15. The ten complex extents have unit sum before taking any limits.
theorem normalized {n : ℕ} [NeZero n] {ε : ℝ} {r : Fin 10 → ℂ} (h : IKKT.profile n ε r) :
    ∑ i, r i = 1 := by
  obtain ⟨_,_,_,nz,ratio⟩ := h
  simp_rw [ratio]
  rw [← Finset.sum_div, div_self nz]

-- U19. The spin-up entries isolate W₀, so their ratio tends to ‖W₀‖ / ‖A‖.
theorem spin_up_ratio {s : ℕ → ProtonDecay.Measurement} {A W₀ c : ℂ} (hA : A ≠ 0)
    (hv : Tendsto (fun n => (s n).vacuum) atTop (𝓝 (A • (1 : Mat (Fin 2)))))
    (ht : Tendsto (fun n => (s n).transition) atTop
      (𝓝 (W₀ • (1 : Mat (Fin 2)) + c • (1 - Qubit.σz)))) :
    Tendsto (fun n => ‖(s n).transition 0 0‖ / ‖(s n).vacuum 0 0‖) atTop
      (𝓝 (‖W₀‖ / ‖A‖)) := by
  have entry {f : ℕ → Mat (Fin 2)} {M : Mat (Fin 2)} (h : Tendsto f atTop (𝓝 M)) :
      Tendsto (fun n => ‖f n 0 0‖) atTop (𝓝 ‖M 0 0‖) :=
    (((continuous_id.matrix_elem 0 0).tendsto M).comp h).norm
  simpa [Qubit.σz, Pi.div_def] using (entry ht).div (entry hv) (by simpa using hA)

end CheckTargetSanity
