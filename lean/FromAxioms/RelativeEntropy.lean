import FromAxioms.StrongSubadditivity

/-!
# Quantum relative entropy at arbitrary rank

A state is supported on another if every positive test impossible on
the latter is impossible on the former. Use this criterion directly,
so that the finite value of `Real.log 0` never substitutes for infinity.
-/

namespace FromAxioms.RelativeEntropy

open Matrix Real MeasureTheory StrongSubadditivity
open scoped ComplexOrder
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ}

omit [DecidableEq n] in
/-- Support inclusion, expressed by the positive tests with zero expectation. -/
def Supported (ρ σ : Matrix n n ℂ) : Prop :=
  ∀ E : Matrix n n ℂ, E.PosSemidef → (σ * E).trace.re = 0 → (ρ * E).trace.re = 0

open scoped Classical in
/-- Umegaki relative entropy in nats, with the extended value at a support failure. -/
def relativeEntropy (ρ σ : Matrix n n ℂ) : EReal :=
  if Supported ρ σ then ↑(ρ * (cfc log ρ - cfc log σ)).trace.re else ⊤

theorem of_support (hs : Supported ρ σ) :
    relativeEntropy ρ σ = ↑(ρ * (cfc log ρ - cfc log σ)).trace.re := by
  classical
  exact if_pos hs

theorem top_iff : relativeEntropy ρ σ = ⊤ ↔ ¬Supported ρ σ := by
  classical
  simp [relativeEntropy, EReal.coe_ne_top]

theorem self (ρ : Matrix n n ℂ) : relativeEntropy ρ ρ = 0 := by
  rw [of_support (ρ := ρ) (σ := ρ) (fun _ _ h => h)]
  simp

open scoped MatrixOrder in
private theorem zero_reading (hρ : ρ.PosSemidef) {E : Matrix n n ℂ} (he : E.PosSemidef)
    (hz : (ρ * E).trace.re = 0) : ρ * E = 0 := by
  let A := CFC.sqrt ρ
  let B := CFC.sqrt E
  have ha : Aᴴ = A := (CFC.sqrt_nonneg ρ).posSemidef.isHermitian
  have hb : Bᴴ = B := (CFC.sqrt_nonneg E).posSemidef.isHermitian
  have ea : A * A = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have eb : B * B = E := CFC.sqrt_mul_sqrt_self E he.nonneg
  have ht : (ρ * E).trace = 0 :=
    Complex.ext hz (Capacity.trace_mul_posSemidef_nonneg ρ E hρ he).2
  have h : A * B = 0 := by
    apply conjTranspose_mul_self_eq_zero.mp
    apply (posSemidef_conjTranspose_mul_self _).trace_eq_zero_iff.mp
    rw [conjTranspose_mul, ha, hb, ← Matrix.mul_assoc, Matrix.mul_assoc B A A, ea,
      trace_mul_cycle, eb, trace_mul_comm, ht]
  rw [← ea, ← eb, ← Matrix.mul_assoc, Matrix.mul_assoc A A B, h, Matrix.mul_zero, Matrix.zero_mul]

/-- The positive-test definition is exactly inclusion of kernels in
the reverse direction. In particular, a single vector in the kernel
of the reference but outside the other kernel forces infinity. -/
theorem supported_iff_kernel (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    Supported ρ σ ↔ ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0 := by
  constructor
  · intro hs v hv
    have h := posSemidef_vecMulVec_self_star v
    have e := zero_reading hρ h (hs _ h (by rw [mul_vecMulVec, hv, zero_vecMulVec]; simp))
    rw [mul_vecMulVec, vecMulVec_eq_zero, star_eq_zero] at e
    exact e.elim id fun h0 => by simp [h0]
  · intro hk E he hz
    have e := zero_reading hσ he hz
    have h : ρ * E = 0 := by
      ext i j
      have hcol : σ *ᵥ (fun k => E k j) = 0 := funext fun k => congrArg (fun X => X k j) e
      exact congrFun (hk _ hcol) i
    simp [h]

theorem infinite_iff (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropy ρ σ = ⊤ ↔ ∃ v : n → ℂ, σ *ᵥ v = 0 ∧ ρ *ᵥ v ≠ 0 := by
  rw [top_iff, supported_iff_kernel hρ hσ]
  push Not
  rfl

private theorem spectral (h : ρ.PosSemidef) :
    ∃ U : Matrix n n ℂ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      ρ = U * StrongSubadditivity.diagR h.isHermitian.eigenvalues * Uᴴ ∧
      cfc log ρ = U * StrongSubadditivity.diagR (log ∘ h.isHermitian.eigenvalues) * Uᴴ := by
  let u := h.isHermitian.eigenvectorUnitary
  refine ⟨u, Unitary.coe_mul_star_self u, Unitary.coe_star_mul_self u,
    h.isHermitian.spectral_theorem, ?_⟩
  rw [h.isHermitian.cfc_eq]
  rfl

/-- A nonzero weight in the overlap of the spectral bases only
contributes where both logarithms are finite. -/
private theorem support_cell (hs : Supported ρ σ) (U V : Matrix n n ℂ)
    (hv : V * Vᴴ = 1) (hv' : Vᴴ * V = 1) (p q : n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (er : ρ = U * StrongSubadditivity.diagR p * Uᴴ)
    (es : σ = V * StrongSubadditivity.diagR q * Vᴴ) (i j : n)
    (hw : p i * Complex.normSq (StrongSubadditivity.rot U V 1 i j) ≠ 0) :
    p i ≠ 0 ∧ q j ≠ 0 := by
  refine ⟨left_ne_zero_of_mul hw, ?_⟩
  intro hz
  let g := fun l : n => if l = j then (1 : ℝ) else 0
  let E := V * StrongSubadditivity.diagR g * Vᴴ
  have he : E.PosSemidef := by
    apply PosSemidef.mul_mul_conjTranspose_same
    apply PosSemidef.diagonal
    intro l
    exact Complex.nonneg_iff.mpr ⟨show 0 ≤ g l by unfold g; split <;> norm_num, rfl⟩
  have hez : (σ * E).trace.re = 0 := by
    unfold E
    rw [es, StrongSubadditivity.diag_trace V hv']
    simp [g, mul_ite, hz]
  have ht := hs E he hez
  unfold E at ht
  rw [er, StrongSubadditivity.trace_weights U V hv hv' p g] at ht
  simp [g, mul_ite] at ht
  exact hw ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
    mul_nonneg (hp k) (Complex.normSq_nonneg _))).mp ht i (Finset.mem_univ i))

/-- The spectral formula, with support checked on each pair of eigenvalues. -/
private theorem expansion (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hs : Supported ρ σ) :
    ∃ (U V : Matrix n n ℂ) (p q : n → ℝ),
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧
      (∀ i, 0 ≤ p i) ∧ (∀ j, 0 ≤ q j) ∧
      ρ = U * StrongSubadditivity.diagR p * Uᴴ ∧ σ = V * StrongSubadditivity.diagR q * Vᴴ ∧
      (∀ i j, p i * Complex.normSq (StrongSubadditivity.rot U V 1 i j) ≠ 0 →
        p i ≠ 0 ∧ q j ≠ 0) ∧
      (ρ * (cfc log ρ - cfc log σ)).trace.re =
        ∑ i, ∑ j, p i * Complex.normSq (StrongSubadditivity.rot U V 1 i j) *
          (log (p i) - log (q j)) := by
  obtain ⟨U, hu, hu', er, lr⟩ := spectral hρ
  obtain ⟨V, hv, hv', es, ls⟩ := spectral hσ
  refine ⟨U, V, _, _, hu, hu', hv, hv', hρ.eigenvalues_nonneg, hσ.eigenvalues_nonneg,
    er, es, support_cell hs U V hv hv' _ _ hρ.eigenvalues_nonneg er es, ?_⟩
  rw [lr, ls]
  nth_rw 1 [er]
  rw [mul_sub, trace_sub, Complex.sub_re,
    StrongSubadditivity.diag_trace U hu', StrongSubadditivity.trace_weights U V hv hv']
  simp only [Function.comp_apply, mul_sub, Finset.sum_sub_distrib]
  rw [StrongSubadditivity.row_weights U V hu' hv]

/-- Relative entropy is the integral of the same pointwise variational
problem that represents negative conditional entropy. -/
theorem variational (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hs : Supported ρ σ) :
    ∃ f : ℝ → ℝ, IntervalIntegrable f volume 0 1 ∧
      relativeEntropy ρ σ = ↑(∫ t in (0 : ℝ)..1, f t) ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        IsGreatest (Set.range (quadraticTest ρ σ t)) (t * f t) := by
  obtain ⟨U, V, p, q, hu, hu', hv, hv', hp, hq, er, es, hc, he⟩ := expansion hρ hσ hs
  let W := StrongSubadditivity.rot U V 1
  let k := fun i j => StrongSubadditivity.kernel (p i * Complex.normSq (W i j)) (p i) (q j)
  have cell i j := StrongSubadditivity.kernel_integral (hp i) (hq j) (hc i j)
  have hi i := StrongSubadditivity.sum_int (k i) (fun j => (cell i j).1)
  refine ⟨StrongSubadditivity.rate p q W,
    StrongSubadditivity.sum_int (fun i t => ∑ j, k i j t) hi, ?_, ?_⟩
  · rw [of_support hs, he]
    congr 1
    unfold StrongSubadditivity.rate
    rw [intervalIntegral.integral_finsetSum (f := fun i t => ∑ j, k i j t) (fun i _ => hi i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum (f := k i) (fun j _ => (cell i j).1)]
    exact Finset.sum_congr rfl fun j _ => (cell i j).2.symm
  · intro t ht
    rw [er, es]
    exact StrongSubadditivity.test_max U V hu hu' hv hv' p q hp hq ht

private theorem cell_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℂ)
    (hs : a * Complex.normSq z ≠ 0 → a ≠ 0 ∧ b ≠ 0) :
    (a - b) * Complex.normSq z ≤ a * Complex.normSq z * (log a - log b) ∧
    ((a - b) * Complex.normSq z = a * Complex.normSq z * (log a - log b) →
      (a : ℂ) * z = z * (b : ℂ)) := by
  by_cases hz : z = 0
  · simp [hz]
  by_cases he : a = b
  · simp [he, mul_comm]
  have hw : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  suffices a - b < a * (log a - log b) by
    have h := mul_lt_mul_of_pos_right this hw
    rw [mul_right_comm a] at h
    exact ⟨h.le, fun e => (h.ne e).elim⟩
  rcases ha.eq_or_lt with ha | ha
  · subst a
    simp [lt_of_le_of_ne hb he]
  have hbp : 0 < b := lt_of_le_of_ne hb (hs (mul_pos ha hw).ne').2.symm
  have h := mul_lt_mul_of_pos_left (self_sub_one_lt_mul_log (div_pos ha hbp).le
    (show a / b ≠ 1 by rw [ne_eq, div_eq_iff hbp.ne', one_mul]; exact he)) hbp
  rwa [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hbp.ne', mul_one, log_div ha.ne' hbp.ne'] at h

private theorem mass_difference (U V : Matrix n n ℂ) (hu : U * Uᴴ = 1)
    (hv : V * Vᴴ = 1) (hv' : Vᴴ * V = 1) (p q : n → ℝ)
    (er : ρ = U * StrongSubadditivity.diagR p * Uᴴ)
    (es : σ = V * StrongSubadditivity.diagR q * Vᴴ) :
    (∑ i, ∑ j, (p i - q j) * Complex.normSq (StrongSubadditivity.rot U V 1 i j)) =
      ρ.trace.re - σ.trace.re := by
  have a := StrongSubadditivity.trace_weights U V hv hv' p (fun _ => 1)
  have b := StrongSubadditivity.trace_weights U V hv hv' (fun _ => 1) q
  have h1 : StrongSubadditivity.diagR (fun _ : n => 1) = 1 := by
    simp [StrongSubadditivity.diagR]
  rw [← er, h1, Matrix.mul_one, hv, Matrix.mul_one] at a
  rw [← es, h1, Matrix.mul_one, hu, Matrix.one_mul] at b
  simp only [sub_mul, Finset.sum_sub_distrib, a, b, one_mul, mul_comm]

/-- Klein's inequality with its equality condition, also for matrices
of unequal mass or with a nontrivial kernel. -/
theorem klein (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    ↑(ρ.trace.re - σ.trace.re) ≤ relativeEntropy ρ σ ∧
    (↑(ρ.trace.re - σ.trace.re) = relativeEntropy ρ σ → ρ = σ) := by
  by_cases hs : Supported ρ σ
  · obtain ⟨U, V, p, q, hu, _, hv, hv', hp, hq, er, es, hc, he⟩ := expansion hρ hσ hs
    have b i j := cell_bound (hp i) (hq j) _ (hc i j)
    have row i := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (b i j).1)
    rw [of_support hs, he, ← mass_difference U V hu hv hv' p q er es,
      EReal.coe_le_coe_iff, EReal.coe_eq_coe_iff]
    refine ⟨Finset.sum_le_sum (fun i _ => row i), ?_⟩
    intro heq
    have hr := (Finset.sum_eq_sum_iff_of_le (fun i _ => row i)).mp heq
    let W := StrongSubadditivity.rot U V 1
    have hw : StrongSubadditivity.diagR p * W = W * StrongSubadditivity.diagR q := by
      ext i j
      rw [StrongSubadditivity.diagR, StrongSubadditivity.diagR, diagonal_mul, mul_diagonal]
      exact (b i j).2 ((Finset.sum_eq_sum_iff_of_le (fun l _ => (b i l).1)).mp
        (hr i (Finset.mem_univ i)) j (Finset.mem_univ j))
    have hh := congrArg (fun Z : Matrix n n ℂ => U * Z * Vᴴ) hw
    simp only [W, StrongSubadditivity.rot, Matrix.mul_one, ← Matrix.mul_assoc, hu, Matrix.one_mul] at hh
    rw [Matrix.mul_assoc _ V Vᴴ, hv, Matrix.mul_one] at hh
    exact er.trans (hh.trans es.symm)
  · rw [top_iff.mpr hs]
    exact ⟨le_top, fun h => (EReal.coe_ne_top _ h).elim⟩

theorem nonneg (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (ha : ρ.trace = 1) (hb : σ.trace = 1) :
    0 ≤ relativeEntropy ρ σ := by
  simpa [ha, hb] using (klein hρ hσ).1

theorem eq_zero_iff (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (ha : ρ.trace = 1) (hb : σ.trace = 1) :
    relativeEntropy ρ σ = 0 ↔ ρ = σ := by
  refine ⟨fun h => (klein hρ hσ).2 ?_, ?_⟩
  · simp [ha, hb, h]
  · rintro rfl
    exact self _

end
end FromAxioms.RelativeEntropy
