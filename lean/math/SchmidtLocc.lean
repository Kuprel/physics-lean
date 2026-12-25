import math.Locc
import math.SchmidtProtocol
import math.CodeRecovery

/-!
# Nielsen's theorem for general LOCC

`SchmidtProtocol.nielsen` is about protocols that measure in the current Schmidt bases. The relation
`Locc.LabReachable` also allows added systems, discarded parts, mixed intermediate states and
laboratories that change size. For states in Schmidt form the condition is the same: `p` can be
converted to `q` exactly when `q` majorizes `p`. So nothing is gained from the additional freedom.
-/

open Matrix
open scoped ComplexOrder Kronecker

namespace Theory.SchmidtLocc
noncomputable section
open Locc SchmidtProtocol

section Basic
variable {A B A' B' D : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype D]

/-- The pure state with amplitudes `M a b`. -/
def st (M : Matrix A B ℂ) : Matrix (A × B) (A × B) ℂ :=
  vecMulVec (fun x => M x.1 x.2) (star fun x => M x.1 x.2)

omit [Fintype A] [Fintype B] in
theorem st_apply (M : Matrix A B ℂ) (x y : A × B) :
    st M x y = M x.1 x.2 * star (M y.1 y.2) := rfl

omit [Fintype A'] [Fintype B'] in
theorem st_conj (K : Matrix A' A ℂ) (L : Matrix B' B ℂ) (M : Matrix A B ℂ) :
    (K ⊗ₖ L) * st M * (K ⊗ₖ L)ᴴ = st (K * M * Lᵀ) := by
  have h : (K ⊗ₖ L) *ᵥ (fun x : A × B => M x.1 x.2) = fun x => (K * M * Lᵀ) x.1 x.2 := by
    funext ⟨i, j⟩
    simp only [Matrix.mul_apply, Finset.sum_mul, mulVec, dotProduct, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  unfold st
  rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, h]

/-- Entrywise conjugate. -/
def bar (X : Matrix A B ℂ) : Matrix A B ℂ := X.map (starRingEnd ℂ)

omit [Fintype A] [Fintype D] in
theorem bar_mul (X : Matrix A B ℂ) (Y : Matrix B D ℂ) : bar (X * Y) = bar X * bar Y :=
  Matrix.map_mul

omit [Fintype A] [Fintype B] in
theorem bar_ct (X : Matrix A B ℂ) : bar Xᴴ = Xᵀ := by ext i j; simp [bar]

omit [Fintype A] [Fintype B] in
theorem ct_bar (X : Matrix A B ℂ) : (bar X)ᴴ = bar Xᴴ := by ext i j; simp [bar]

omit [Fintype A] [Fintype B] in
theorem tr_ct (X : Matrix A B ℂ) : (Xᵀ)ᴴ = bar X := by ext i j; simp [bar]

omit [Fintype A] [Fintype B] in
theorem bar_sum {L : Type*} (s : Finset L) (X : L → Matrix A B ℂ) :
    bar (∑ l ∈ s, X l) = ∑ l ∈ s, bar (X l) := by
  ext i j; simp [bar, Matrix.sum_apply]

omit [Fintype A] [Fintype B] in
theorem bar_smul (r : ℝ) (X : Matrix A B ℂ) : bar ((r : ℂ) • X) = (r : ℂ) • bar X := by
  ext i j; simp [bar]

/-- The reduced matrix on the first side is a sum of matrices with the spectrum of `Q`. -/
def Good (Q : Matrix D D ℂ) (M : Matrix A B ℂ) : Prop :=
  ∃ (L : Type) (_ : Fintype L) (X : L → Matrix A D ℂ) (c : L → ℝ),
    (∀ l, 0 ≤ c l) ∧ (∀ l, (X l)ᴴ * X l = (c l : ℂ) • Q) ∧ M * Mᴴ = ∑ l, X l * (X l)ᴴ

theorem Good.combine {I : Type} [Fintype I] {E : I → Type*} [∀ i, Fintype (E i)]
    {Q : Matrix D D ℂ} {M : Matrix A B ℂ} (N : ∀ i, Matrix A (E i) ℂ)
    (e : M * Mᴴ = ∑ i, N i * (N i)ᴴ) (h : ∀ i, Good Q (N i)) : Good Q M := by
  choose L inst X c hc hX hN using h
  refine ⟨(i : I) × L i, inferInstance, fun l => X l.1 l.2, fun l => c l.1 l.2,
    fun l => hc _ _, fun l => hX _ _, ?_⟩
  rw [e, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => hN i

theorem Good.scale {Q : Matrix D D ℂ} {M : Matrix A B ℂ} {N : Matrix A B' ℂ} {r : ℝ}
    (hr : 0 ≤ r) (e : M * Mᴴ = (r : ℂ) • (N * Nᴴ)) (h : Good Q N) : Good Q M := by
  obtain ⟨L, inst, X, c, hc, hX, hN⟩ := h
  have sq : (√r : ℂ) * (√r : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]
  refine ⟨L, inst, fun l => (√r : ℂ) • X l, fun l => r * c l, fun l => mul_nonneg hr (hc l),
    fun l => ?_, ?_⟩
  · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hX, smul_smul,
      Complex.star_def, Complex.conj_ofReal, sq, Complex.ofReal_mul]
  · rw [e, hN, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
      Complex.conj_ofReal, sq]

/-- The two reduced matrices have the same nonzero spectrum. -/
theorem Good.swap [DecidableEq A] [DecidableEq B] {Q : Matrix D D ℂ} (hQ : bar Q = Q)
    {M : Matrix A B ℂ} (h : Good Q M) : Good Q Mᵀ := by
  obtain ⟨L, inst, X, c, hc, hX, hM⟩ := h
  have hp : (M * Mᴴ).PosSemidef := posSemidef_self_mul_conjTranspose M
  obtain ⟨R, hR, hRR⟩ : ∃ R : Matrix A A ℂ, Rᴴ = R ∧ R * R = M * Mᴴ := by
    open scoped MatrixOrder in
    exact ⟨CFC.sqrt (M * Mᴴ), (CFC.sqrt_nonneg _).posSemidef.isHermitian,
      CFC.sqrt_mul_sqrt_self _ hp.nonneg⟩
  have g1 : (fromRows R (0 : Matrix B A ℂ))ᴴ * fromRows R (0 : Matrix B A ℂ) = Rᴴ * R := by
    ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have g2 : (fromRows (0 : Matrix A A ℂ) Mᴴ)ᴴ * fromRows (0 : Matrix A A ℂ) Mᴴ = M * Mᴴ := by
    ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type]
  obtain ⟨U, hU, e⟩ := QuantumCode.gram (A := fromRows R (0 : Matrix B A ℂ))
    (B := fromRows (0 : Matrix A A ℂ) Mᴴ) (by rw [g1, g2, hR, hRR])
  let S : Matrix A A ℂ := U.submatrix Sum.inl Sum.inl
  let T : Matrix B A ℂ := U.submatrix Sum.inr Sum.inl
  have e1 : S * R = 0 := by
    ext a a'
    have := congrFun (congrFun e (Sum.inl a)) a'
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, S] using this
  have e2 : T * R = Mᴴ := by
    ext b a'
    have := congrFun (congrFun e (Sum.inr b)) a'
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, T] using this
  have e3 : Sᴴ * S + Tᴴ * T = 1 := by
    ext a a'
    have := congrFun (congrFun hU (Sum.inl a)) (Sum.inl a')
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, S, T, Matrix.one_apply] using this
  have s0 : ∑ l, (S * X l) * (S * X l)ᴴ = 0 := by
    have : S * (M * Mᴴ) * Sᴴ = 0 := by
      rw [← hRR, ← Matrix.mul_assoc, e1, Matrix.zero_mul, Matrix.zero_mul]
    rw [hM, Matrix.mul_sum, Matrix.sum_mul] at this
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using this
  have z (l : L) : S * X l = 0 := by
    have t := congrArg Matrix.trace s0
    rw [trace_sum, trace_zero] at t
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ =>
      (posSemidef_self_mul_conjTranspose (S * X l)).trace_nonneg)).mp t l (Finset.mem_univ l)
    exact self_mul_conjTranspose_eq_zero.mp
      ((posSemidef_self_mul_conjTranspose _).trace_eq_zero_iff.mp this)
  refine ⟨L, inst, fun l => bar (T * X l), c, hc, fun l => ?_, ?_⟩
  · have k : (T * X l)ᴴ * (T * X l) = (X l)ᴴ * X l := by
      calc (T * X l)ᴴ * (T * X l)
          = (S * X l)ᴴ * (S * X l) + (T * X l)ᴴ * (T * X l) := by
            rw [z, Matrix.mul_zero, zero_add]
        _ = (X l)ᴴ * (Sᴴ * S + Tᴴ * T) * X l := by
            simp only [conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = _ := by rw [e3, Matrix.mul_one]
    rw [ct_bar, ← bar_mul, k, hX, bar_smul, hQ]
  · have k : ∑ l, (T * X l) * (T * X l)ᴴ = Mᴴ * M := by
      calc ∑ l, (T * X l) * (T * X l)ᴴ = T * (M * Mᴴ) * Tᴴ := by
            rw [hM, Matrix.mul_sum, Matrix.sum_mul]
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = (T * R) * (T * R)ᴴ := by
            rw [← hRR, conjTranspose_mul, hR]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [e2, conjTranspose_conjTranspose]
    calc Mᵀ * (Mᵀ)ᴴ = bar (Mᴴ * M) := by rw [tr_ct, bar_mul, bar_ct]
      _ = ∑ l, bar (T * X l) * (bar (T * X l))ᴴ := by
          rw [← k, bar_sum]
          exact Finset.sum_congr rfl fun l _ => by rw [bar_mul, ct_bar]

end Basic

section RankOne
variable {ι : Type*} [Fintype ι]

theorem outer_mulVec (a w : ι → ℂ) : vecMulVec a (star a) *ᵥ w = (star a ⬝ᵥ w) • a := by
  ext i
  simp only [mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem rank_one {u v : ι → ℂ} {c : ℝ}
    (h : ((c : ℂ) • vecMulVec u (star u) - vecMulVec v (star v)).PosSemidef) :
    ∃ z : ℂ, v = z • u := by
  let z := (star u ⬝ᵥ v) / (star u ⬝ᵥ u)
  let w := v - z • u
  have hu : star u ⬝ᵥ w = 0 := by
    by_cases h0 : star u ⬝ᵥ u = 0
    · rw [dotProduct_star_self_eq_zero.mp h0]; simp
    · simp only [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, z]
      rw [div_mul_cancel₀ _ h0, sub_self]
  have q := h.dotProduct_mulVec_nonneg w
  rw [sub_mulVec, smul_mulVec, outer_mulVec, outer_mulVec, hu, zero_smul, smul_zero, zero_sub,
    dotProduct_neg, dotProduct_smul, smul_eq_mul] at q
  have sw : star w ⬝ᵥ v = star (star v ⬝ᵥ w) := by
    rw [star_dotProduct]
  rw [sw, Complex.star_def, Complex.mul_conj] at q
  have hv : star v ⬝ᵥ w = 0 := by
    have : Complex.normSq (star v ⬝ᵥ w) ≤ 0 := by
      have h1 := (Complex.le_def.mp q).1
      simp only [Complex.zero_re, Complex.neg_re, Complex.ofReal_re] at h1
      linarith
    exact Complex.normSq_eq_zero.mp (le_antisymm this (Complex.normSq_nonneg _))
  have hw : star w ⬝ᵥ w = 0 := by
    have : star w = star v - star z • star u := by simp [w]
    rw [this, sub_dotProduct, smul_dotProduct, hv, hu, smul_zero, sub_zero]
  exact ⟨z, sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hw)⟩

theorem below_rank_one [DecidableEq ι] {u : ι → ℂ} {c : ℝ} {σ : Matrix ι ι ℂ}
    (hσ : σ.PosSemidef) (h : ((c : ℂ) • vecMulVec u (star u) - σ).PosSemidef) :
    ∃ d : ℝ, 0 ≤ d ∧ σ = (d : ℂ) • vecMulVec u (star u) := by
  obtain ⟨R, hR⟩ : ∃ R : Matrix ι ι ℂ, σ = R * Rᴴ := by
    open scoped MatrixOrder in
    refine ⟨CFC.sqrt σ, ?_⟩
    rw [(CFC.sqrt_nonneg σ).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self σ hσ.nonneg]
  have hs : σ = ∑ k, vecMulVec (fun i => R i k) (star fun i => R i k) := by
    rw [hR]; ext i j
    simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]
  have col (k : ι) : ∃ z : ℂ, (fun i => R i k) = z • u := by
    apply rank_one (c := c)
    have e : (c : ℂ) • vecMulVec u (star u) - vecMulVec (fun i => R i k) (star fun i => R i k) =
        ((c : ℂ) • vecMulVec u (star u) - σ) +
          ∑ j ∈ Finset.univ.erase k, vecMulVec (fun i => R i j) (star fun i => R i j) := by
      have := Finset.add_sum_erase Finset.univ
        (fun k => vecMulVec (fun i => R i k) (star fun i => R i k)) (Finset.mem_univ k)
      rw [hs, ← this]; abel
    rw [e]
    exact h.add (posSemidef_sum _ fun j _ => posSemidef_vecMulVec_self_star _)
  choose z hz using col
  refine ⟨∑ k, Complex.normSq (z k), Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _, ?_⟩
  rw [hs, Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hz]
  ext i j
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul',
    Matrix.smul_apply, ← Complex.mul_conj, Complex.star_def]
  ring

end RankOne

section Reach

theorem ancillaAlice_pos {m n e : Type*} [Fintype m] [Fintype n] [Fintype e]
    {ρ : Matrix (m × n) (m × n) ℂ} {τ : Matrix e e ℂ} (hρ : ρ.PosSemidef) (hτ : τ.PosSemidef) :
    (ancillaAlice ρ τ).PosSemidef := by
  have e : ancillaAlice ρ τ = (ρ ⊗ₖ τ).submatrix (fun x => ((x.1.1, x.2), x.1.2))
    (fun x => ((x.1.1, x.2), x.1.2)) := rfl
  rw [e]
  exact (hρ.kronecker hτ).submatrix _

theorem ancillaBob_pos {m n e : Type*} [Fintype m] [Fintype n] [Fintype e]
    {ρ : Matrix (m × n) (m × n) ℂ} {τ : Matrix e e ℂ} (hρ : ρ.PosSemidef) (hτ : τ.PosSemidef) :
    (ancillaBob ρ τ).PosSemidef := by
  have e : ancillaBob ρ τ = (ρ ⊗ₖ τ).submatrix (fun x => ((x.1, x.2.1), x.2.2))
    (fun x => ((x.1, x.2.1), x.2.2)) := rfl
  rw [e]
  exact (hρ.kronecker hτ).submatrix _

theorem reach_pos {S T : LabState} (h : LabReachable S T) :
    S.ρ.PosSemidef → T.ρ.PosSemidef := by
  induction h with
  | refl _ => exact id
  | alice S K _ σ _ ih =>
    intro hρ
    show (∑ i, σ i).PosSemidef
    exact posSemidef_sum _ fun i _ => ih i (hρ.mul_mul_conjTranspose_same _)
  | bob S K _ σ _ ih =>
    intro hρ
    show (∑ i, σ i).PosSemidef
    exact posSemidef_sum _ fun i _ => ih i (hρ.mul_mul_conjTranspose_same _)
  | addAlice S τ hτ _ T _ ih => exact fun hρ => ih (ancillaAlice_pos hρ hτ)
  | addBob S τ hτ _ T _ ih => exact fun hρ => ih (ancillaBob_pos hρ hτ)
  | discardAlice ρ T _ ih =>
    exact fun hρ => ih (posSemidef_sum _ fun c _ => hρ.submatrix _)
  | discardBob ρ T _ ih =>
    exact fun hρ => ih (posSemidef_sum _ fun c _ => hρ.submatrix _)

/-- A nonzero vector below a state of trace one. -/
theorem vector_below {e : Type*} [Fintype e] [DecidableEq e] {τ : Matrix e e ℂ}
    (hτ : τ.PosSemidef) (h1 : τ.trace = 1) :
    ∃ a : e → ℂ, a ≠ 0 ∧ (τ - vecMulVec a (star a)).PosSemidef := by
  obtain ⟨R, hR⟩ : ∃ R : Matrix e e ℂ, τ = R * Rᴴ := by
    open scoped MatrixOrder in
    refine ⟨CFC.sqrt τ, ?_⟩
    rw [(CFC.sqrt_nonneg τ).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self τ hτ.nonneg]
  have hs : τ = ∑ k, vecMulVec (fun i => R i k) (star fun i => R i k) := by
    rw [hR]; ext i j
    simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]
  obtain ⟨k, hk⟩ : ∃ k, (fun i => R i k) ≠ 0 := by
    by_contra! hc
    have : R = 0 := by ext i k; exact congrFun (hc k) i
    rw [hR, this, Matrix.zero_mul, trace_zero] at h1
    exact zero_ne_one h1
  refine ⟨_, hk, ?_⟩
  have := Finset.add_sum_erase Finset.univ
    (fun k => vecMulVec (fun i => R i k) (star fun i => R i k)) (Finset.mem_univ k)
  rw [hs, ← this, add_sub_cancel_left]
  exact posSemidef_sum _ fun j _ => posSemidef_vecMulVec_self_star _

variable {D : Type*} [Fintype D]

/-- A multiple of one pure state whose reduced matrix has the spectrum of `Q`. -/
def Target (Q : Matrix D D ℂ) (T : LabState) : Prop :=
  ∃ (φ : Matrix T.A T.B ℂ) (X : Matrix T.A D ℂ) (c : ℝ),
    0 ≤ c ∧ T.ρ = (c : ℂ) • st φ ∧ Xᴴ * X = Q ∧ φ * φᴴ = X * Xᴴ

theorem norm_pos_of {e : Type*} [Fintype e] {a : e → ℂ} (ha : a ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ (r : ℂ) = ∑ x, a x * star (a x) := by
  refine ⟨∑ x, Complex.normSq (a x), ?_, ?_⟩
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp ha
    exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨x, Finset.mem_univ _, Complex.normSq_pos.mpr hx⟩
  · rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [Complex.star_def, Complex.mul_conj]

theorem main {Q : Matrix D D ℂ} (hQ : bar Q = Q) {S T : LabState} (h : LabReachable S T) :
    S.ρ.PosSemidef → Target Q T → ∀ M : Matrix S.A S.B ℂ, (S.ρ - st M).PosSemidef → Good Q M := by
  induction h with
  | refl S =>
    rintro hp ⟨φ, X, c, hc, e, hX, hφ⟩ M hM
    rw [e] at hM
    obtain ⟨z, hz⟩ := rank_one hM
    have eM : M = z • φ := by ext a b; exact congrFun hz (a, b)
    have g : Good Q φ := ⟨Unit, inferInstance, fun _ => X, fun _ => 1, fun _ => zero_le_one,
      fun _ => by simp [hX], by simp [hφ]⟩
    refine g.scale (Complex.normSq_nonneg z) ?_
    rw [eM, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
      Complex.mul_conj]
  | alice S K hK σ hr ih =>
    classical
    rintro hp ⟨φ, X, c, hc, e, hX, hφ⟩ M hM
    have pos (i) := reach_pos (hr i) (hp.mul_mul_conjTranspose_same _)
    have below (i) : ∃ d : ℝ, 0 ≤ d ∧ σ i = (d : ℂ) • st φ := by
      apply below_rank_one (c := c) (pos i)
      have t : (∑ i, σ i) = (c : ℂ) • st φ := e
      have := Finset.add_sum_erase Finset.univ σ (Finset.mem_univ i)
      change ((c : ℂ) • st φ - σ i).PosSemidef
      rw [← t, ← this, add_sub_cancel_left]
      exact posSemidef_sum _ fun j _ => pos j
    have good (i) : Good Q (K i * M) := by
      obtain ⟨d, hd, ed⟩ := below i
      refine ih i (hp.mul_mul_conjTranspose_same _) ⟨φ, X, d, hd, ed, hX, hφ⟩ _ ?_
      have := hM.mul_mul_conjTranspose_same (K i ⊗ₖ (1 : Matrix S.B S.B ℂ))
      rwa [Matrix.mul_sub, Matrix.sub_mul, st_conj, transpose_one, Matrix.mul_one] at this
    have : Good Q Mᵀ := by
      refine Good.combine (fun i => (K i * M)ᵀ) ?_ fun i => (good i).swap hQ
      have k : ∑ i, (K i)ᵀ * bar (K i) = 1 := by
        have := congrArg bar hK
        rw [bar_sum] at this
        simp only [bar_mul, bar_ct] at this
        rw [this]
        ext i j; by_cases hij : i = j <;> simp [bar, Matrix.one_apply, hij]
      calc Mᵀ * (Mᵀ)ᴴ = Mᵀ * (∑ i, (K i)ᵀ * bar (K i)) * bar M := by
            rw [k, Matrix.mul_one, tr_ct]
        _ = _ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [tr_ct, bar_mul, transpose_mul]
            simp only [Matrix.mul_assoc]
    simpa using this.swap hQ
  | bob S K hK σ hr ih =>
    classical
    rintro hp ⟨φ, X, c, hc, e, hX, hφ⟩ M hM
    have pos (i) := reach_pos (hr i) (hp.mul_mul_conjTranspose_same _)
    have below (i) : ∃ d : ℝ, 0 ≤ d ∧ σ i = (d : ℂ) • st φ := by
      apply below_rank_one (c := c) (pos i)
      have t : (∑ i, σ i) = (c : ℂ) • st φ := e
      have := Finset.add_sum_erase Finset.univ σ (Finset.mem_univ i)
      change ((c : ℂ) • st φ - σ i).PosSemidef
      rw [← t, ← this, add_sub_cancel_left]
      exact posSemidef_sum _ fun j _ => pos j
    have good (i) : Good Q (M * (K i)ᵀ) := by
      obtain ⟨d, hd, ed⟩ := below i
      refine ih i (hp.mul_mul_conjTranspose_same _) ⟨φ, X, d, hd, ed, hX, hφ⟩ _ ?_
      have := hM.mul_mul_conjTranspose_same ((1 : Matrix S.A S.A ℂ) ⊗ₖ K i)
      rwa [Matrix.mul_sub, Matrix.sub_mul, st_conj, Matrix.one_mul] at this
    refine Good.combine (fun i => M * (K i)ᵀ) ?_ good
    have k : ∑ i, (K i)ᵀ * bar (K i) = 1 := by
      have := congrArg bar hK
      rw [bar_sum] at this
      simp only [bar_mul, bar_ct] at this
      rw [this]
      ext i j; by_cases hij : i = j <;> simp [bar, Matrix.one_apply, hij]
    calc M * Mᴴ = M * (∑ i, (K i)ᵀ * bar (K i)) * Mᴴ := by rw [k, Matrix.mul_one]
      _ = _ := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [conjTranspose_mul, tr_ct]
          simp only [Matrix.mul_assoc]
  | addAlice S τ hτ hτ1 T hr ih =>
    rintro hp ht M hM
    obtain ⟨a, ha, hb⟩ := vector_below hτ hτ1
    obtain ⟨r, hr0, er⟩ := norm_pos_of ha
    let M' : Matrix (S.A × _) S.B ℂ := Matrix.of fun x b => M x.1 b * a x.2
    have g : Good Q M' := by
      refine ih (ancillaAlice_pos hp hτ) ht M' ?_
      have e : ancillaAlice S.ρ τ - st M' = ancillaAlice (S.ρ - st M) τ +
          ancillaAlice (st M) (τ - vecMulVec a (star a)) := by
        ext ⟨⟨x, k⟩, y⟩ ⟨⟨x', k'⟩, y'⟩
        simp only [ancillaAlice, st_apply, M', Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply,
          vecMulVec_apply, Pi.star_apply, star_mul']
        ring
      show (ancillaAlice S.ρ τ - st M').PosSemidef
      rw [e]
      exact (ancillaAlice_pos hM hτ).add
        (ancillaAlice_pos (posSemidef_vecMulVec_self_star _) hb)
    have t : Good Q Mᵀ := by
      refine (g.swap hQ).scale (r := r⁻¹) (inv_nonneg.mpr hr0.le) ?_
      have e : M'ᵀ * (M'ᵀ)ᴴ = (r : ℂ) • (Mᵀ * (Mᵀ)ᴴ) := by
        ext b b'
        simp only [Matrix.mul_apply, transpose_apply, conjTranspose_apply, M', Matrix.of_apply,
          Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, er, star_mul']
        rw [Finset.sum_mul_sum, Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => by ring
      rw [e, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr0.ne', Complex.ofReal_one, one_smul]
    simpa using t.swap hQ
  | addBob S τ hτ hτ1 T hr ih =>
    rintro hp ht M hM
    obtain ⟨a, ha, hb⟩ := vector_below hτ hτ1
    obtain ⟨r, hr0, er⟩ := norm_pos_of ha
    let M' : Matrix S.A (S.B × _) ℂ := Matrix.of fun x b => M x b.1 * a b.2
    have g : Good Q M' := by
      refine ih (ancillaBob_pos hp hτ) ht M' ?_
      have e : ancillaBob S.ρ τ - st M' = ancillaBob (S.ρ - st M) τ +
          ancillaBob (st M) (τ - vecMulVec a (star a)) := by
        ext ⟨x, ⟨y, k⟩⟩ ⟨x', ⟨y', k'⟩⟩
        simp only [ancillaBob, st_apply, M', Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply,
          vecMulVec_apply, Pi.star_apply, star_mul']
        ring
      show (ancillaBob S.ρ τ - st M').PosSemidef
      rw [e]
      exact (ancillaBob_pos hM hτ).add
        (ancillaBob_pos (posSemidef_vecMulVec_self_star _) hb)
    refine g.scale (r := r⁻¹) (inv_nonneg.mpr hr0.le) ?_
    have e : M' * M'ᴴ = (r : ℂ) • (M * Mᴴ) := by
      ext b b'
      simp only [Matrix.mul_apply, conjTranspose_apply, M', Matrix.of_apply,
        Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, er, star_mul']
      rw [Finset.sum_mul_sum, Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr0.ne', Complex.ofReal_one, one_smul]
  | @discardAlice A' E B _ _ _ _ _ _ ρ T hr ih =>
    rintro hp ht M hM
    let N (k : E) : Matrix A' B ℂ := M.submatrix (fun a => (a, k)) id
    have hN (k : E) : Good Q (N k) := by
      refine ih (posSemidef_sum _ fun c _ => hp.submatrix _) ht (N k) ?_
      have e : traceOutAlice ρ - st (N k) =
          ∑ c, (ρ - st M).submatrix (fun x : A' × B => ((x.1, c), x.2)) (fun x => ((x.1, c), x.2)) +
          ∑ c ∈ Finset.univ.erase k, st (N c) := by
        have s := Finset.add_sum_erase Finset.univ (fun c => st (N c)) (Finset.mem_univ k)
        have t : (∑ c, (ρ - st M).submatrix (fun x : A' × B => ((x.1, c), x.2))
            (fun x => ((x.1, c), x.2))) = traceOutAlice ρ - ∑ c, st (N c) := by
          rw [traceOutAlice, ← Finset.sum_sub_distrib]
          rfl
        rw [t, ← s]; abel
      show (traceOutAlice ρ - st (N k)).PosSemidef
      rw [e]
      exact (posSemidef_sum _ fun c _ => hM.submatrix _).add
        (posSemidef_sum _ fun c _ => posSemidef_vecMulVec_self_star _)
    have t : Good Q Mᵀ := by
      refine Good.combine (fun k => (N k)ᵀ) ?_ fun k => (hN k).swap hQ
      ext b b'
      simp only [Matrix.mul_apply, Matrix.sum_apply, transpose_apply, conjTranspose_apply,
        Fintype.sum_prod_type, N, submatrix_apply, id]
      exact Finset.sum_comm
    simpa using t.swap hQ
  | @discardBob A B' E _ _ _ _ _ _ ρ T hr ih =>
    rintro hp ht M hM
    let N (k : E) : Matrix A B' ℂ := M.submatrix id (fun b => (b, k))
    have hN (k : E) : Good Q (N k) := by
      refine ih (posSemidef_sum _ fun c _ => hp.submatrix _) ht (N k) ?_
      have e : traceOutBob ρ - st (N k) =
          ∑ c, (ρ - st M).submatrix (fun x : A × B' => (x.1, (x.2, c))) (fun x => (x.1, (x.2, c))) +
          ∑ c ∈ Finset.univ.erase k, st (N c) := by
        have s := Finset.add_sum_erase Finset.univ (fun c => st (N c)) (Finset.mem_univ k)
        have t : (∑ c, (ρ - st M).submatrix (fun x : A × B' => (x.1, (x.2, c)))
            (fun x => (x.1, (x.2, c)))) = traceOutBob ρ - ∑ c, st (N c) := by
          rw [traceOutBob, ← Finset.sum_sub_distrib]
          rfl
        rw [t, ← s]; abel
      show (traceOutBob ρ - st (N k)).PosSemidef
      rw [e]
      exact (posSemidef_sum _ fun c _ => hM.submatrix _).add
        (posSemidef_sum _ fun c _ => posSemidef_vecMulVec_self_star _)
    refine Good.combine N ?_ hN
    ext b b'
    simp only [Matrix.mul_apply, Matrix.sum_apply, conjTranspose_apply,
      Fintype.sum_prod_type, N, submatrix_apply, id]
    exact Finset.sum_comm

end Reach

section Nielsen
variable {D : Type} [Fintype D] [DecidableEq D] {p q : D → ℝ}

omit [Fintype D] in
theorem ket_ct (p : D → ℝ) : (ket p)ᴴ = ket p := by
  rw [ket, diagonal_conjTranspose]
  congr 1; ext i; simp

theorem only_if (hp : Prob p) (hq : Prob q)
    (h : LabReachable (LabState.mk D D (st (ket p))) (LabState.mk D D (st (ket q)))) :
    Majorized p q := by
  have hQ : bar (diagC q) = diagC q := by
    ext i j; by_cases hij : i = j <;> simp [bar, diagC, hij]
  obtain ⟨L, inst, X, c, hc, hX, hM⟩ := main (Q := diagC q) hQ h (posSemidef_vecMulVec_self_star _)
    ⟨ket q, ket q, 1, zero_le_one, by simp, by rw [ket_ct, square hq], rfl⟩ (ket p) (by
      show (st (ket p) - st (ket p)).PosSemidef
      rw [sub_self]; exact PosSemidef.zero)
  rw [ket_ct, square hp] at hM
  have g (l : L) : ∃ U : Op D, Uᴴ * U = 1 ∧ X l * (X l)ᴴ = (c l : ℂ) • (U * diagC q * Uᴴ) := by
    have sq : (√(c l) : ℂ) * (√(c l) : ℂ) = (c l : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hc l)]
    obtain ⟨U, hU, e⟩ := QuantumCode.gram (A := (√(c l) : ℂ) • ket q) (B := X l) (by
      rw [hX, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ket_ct, square hq,
        Complex.star_def, Complex.conj_ofReal, sq])
    refine ⟨U, hU, ?_⟩
    rw [← e, conjTranspose_mul, conjTranspose_smul, ket_ct, Complex.star_def, Complex.conj_ofReal,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq,
      Matrix.mul_assoc, ← Matrix.mul_assoc (ket q), square hq, Matrix.mul_assoc]
  choose U hU e using g
  have mem (l) : U l ∈ unitaryGroup D ℂ := mem_unitaryGroup_iff'.mpr (hU l)
  have total : ∑ l, c l = 1 := by
    have t := congrArg Matrix.trace hM
    rw [trace_sum] at t
    have k (l) : (X l * (X l)ᴴ).trace = (c l : ℂ) := by
      rw [e, trace_smul, trace_mul_cycle, hU, Matrix.one_mul, diagC, trace_diagonal,
        ← Complex.ofReal_sum, hq.2]
      simp
    simp only [k, diagC, trace_diagonal, ← Complex.ofReal_sum, hp.2] at t
    exact_mod_cast t.symm
  refine ⟨∑ l, c l • transition (U l), convex_doublyStochastic.sum_mem (fun l _ => hc l) total
    (fun l _ => stochastic (mem l)), ?_⟩
  funext i
  apply Complex.ofReal_injective
  have hi := congrArg (fun Z : Op D => Z i i) hM
  have lhs : diagC p i i = (p i : ℂ) := by simp [diagC]
  simp only [e, Matrix.sum_apply, Matrix.smul_apply, diagonal_entry, smul_eq_mul, lhs] at hi
  rw [hi, sum_mulVec]
  simp [smul_mulVec, Finset.sum_apply]

theorem reach_smul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ρ σ : Matrix (m × n) (m × n) ℂ} (c : ℂ) (h : Reachable ρ σ) :
    Reachable (c • ρ) (c • σ) := by
  induction h with
  | refl ρ => exact Reachable.refl _
  | alice A hA σ _ ih =>
    rw [Finset.smul_sum]
    refine Reachable.alice A hA _ fun i => ?_
    have := ih i
    rwa [← Matrix.smul_mul, ← Matrix.mul_smul] at this
  | bob A hA σ _ ih =>
    rw [Finset.smul_sum]
    refine Reachable.bob A hA _ fun i => ?_
    have := ih i
    rwa [← Matrix.smul_mul, ← Matrix.mul_smul] at this

theorem realize (h : Protocol q p) : Reachable (st (ket p)) (st (ket q)) := by
  induction h with
  | done => exact Reachable.refl _
  | @measure p J inst w r A V hp hw hr tp basis branch _ ih =>
    have pr (j) : Prob (r j) := hr j
    have nn (j i) : 0 ≤ (w j • r j) i := mul_nonneg (hw.1 j) ((hr j).1 i)
    have sq (j) : ket (w j • r j) * ket (w j • r j) = diagC (w j • r j) := by
      rw [ket, diagonal_mul_diagonal, diagC, diagonal_eq_diagonal_iff]
      intro i
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (nn j i)]
    have g (j) : ∃ U : Op D, Uᴴ * U = 1 ∧ U * (A j * ket p) = ket (w j • r j) * (V j)ᴴ := by
      apply QuantumCode.gram
      rw [conjTranspose_mul, conjTranspose_mul, ket_ct, ket_ct, conjTranspose_conjTranspose]
      calc _ = ket p * ((A j)ᴴ * A j) * ket p := by simp only [Matrix.mul_assoc]
        _ = V j * diagC (w j • r j) * (V j)ᴴ := branch j
        _ = _ := by rw [← sq]; simp only [Matrix.mul_assoc]
    choose U hU e using g
    have total : st (ket q) = ∑ j, ∑ _u : Unit, (w j : ℂ) • st (ket q) := by
      simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul,
        ← Finset.sum_smul, ← Complex.ofReal_sum, hw.2, Complex.ofReal_one]
    rw [total]
    refine Reachable.alice (fun j => U j * A j) ?_ _ fun j => ?_
    · rw [← tp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U j)ᴴ, hU, Matrix.one_mul]
    have v1 : (V j)ᴴ * V j = 1 := (basis j).1
    have v2 : V j * (V j)ᴴ = 1 := (basis j).2
    refine Reachable.bob (fun _ : Unit => (V j)ᵀ) ?_ _ fun _ => ?_
    · simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul]
      have := congrArg Matrix.transpose v2
      rwa [transpose_mul, transpose_one] at this
    rw [st_conj, st_conj]
    have s : (1 : Op D) * (U j * A j * ket p * (1 : Op D)ᵀ) * ((V j)ᵀ)ᵀ = ket (w j • r j) := by
      rw [transpose_one, Matrix.mul_one, Matrix.one_mul, transpose_transpose,
        Matrix.mul_assoc (U j), e, Matrix.mul_assoc, v1, Matrix.mul_one]
    have t : st (ket (w j • r j)) = (w j : ℂ) • st (ket (r j)) := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      have hs : (√(w j) : ℂ) * (√(w j) : ℂ) = (w j : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw.1 j)]
      simp only [st_apply, ket, diagonal_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
        Real.sqrt_mul (hw.1 j), Complex.ofReal_mul, ← hs]
      split_ifs <;> simp
      ring
    rw [s, t]
    exact reach_smul _ (ih j)

/-- **Nielsen's theorem for general LOCC**: `p` can be converted to `q` exactly when `q` majorizes `p`. -/
theorem nielsen_locc (hp : Prob p) (hq : Prob q) :
    LabReachable (LabState.mk D D (st (ket p))) (LabState.mk D D (st (ket q))) ↔
      Majorized p q :=
  ⟨only_if hp hq, fun h => labReachable_of_reachable (realize ((nielsen hp hq).mpr h))⟩

/-- `SchmidtProtocol.Protocol` reaches the same states as `LabReachable`. -/
theorem reachable_iff_protocol (hp : Prob p) (hq : Prob q) :
    LabReachable (LabState.mk D D (st (ket p))) (LabState.mk D D (st (ket q))) ↔ Protocol q p :=
  (nielsen_locc hp hq).trans (nielsen hp hq).symm

end Nielsen
end
end Theory.SchmidtLocc
