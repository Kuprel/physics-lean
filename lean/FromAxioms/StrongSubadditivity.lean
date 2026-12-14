import FromAxioms.Shannon

/-!
# Strong subadditivity of von Neumann entropy

For each 0 < t < 1, maximize a quadratic function of a complex matrix X.
In the eigenbases of ρ and I ⊗ ρB, the entries of X can be chosen independently.
Completing a square gives the maximum. Integrating it after division by t
recovers the difference S(B) - S(AB) up to the entropy scale k.

For eigenvalues p of ρ and q of ρB, the integral uses the logarithmic
difference log p - log q with weight p times a squared overlap. The marginal
trace identity shows that this weight vanishes whenever p or q is zero.

Every X on AB gives X ⊗ I on ABC with the same quadratic value.
Comparing the two maxima gives S(B) - S(AB) ≤ S(BC) - S(ABC).
-/

namespace FromAxioms.StrongSubadditivity

open Matrix Real Composite Shannon MeasureTheory Set
open scoped Kronecker ComplexOrder

noncomputable section

private def denom (p q t : ℝ) := (1 - t) * p + t * q

private def kernel (w p q t : ℝ) := w * (p - q) / denom p q t

private theorem denom_pos {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < denom p q t := by
  unfold denom
  rcases ht.1.eq_or_lt with h|h
  · simp [← h, hp]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hp.le) (mul_pos h hq)

private theorem kernel_integral {w p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : w ≠ 0 → p ≠ 0 ∧ q ≠ 0) :
    IntervalIntegrable (kernel w p q) volume 0 1 ∧
    (∫ t in (0 : ℝ)..1, kernel w p q t) = w * (log p - log q) := by
  by_cases hw : w = 0
  · have z : kernel w p q = fun _ => 0 := by ext; simp [kernel, hw]
    rw [z, hw]
    simp
  have hpos : ∀ t ∈ uIcc (0 : ℝ) 1, 0 < denom p q t := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => denom_pos (lt_of_le_of_ne hp (h hw).1.symm)
      (lt_of_le_of_ne hq (h hw).2.symm) ht
  have hi : IntervalIntegrable (kernel w p q) volume 0 1 :=
    ContinuousOn.intervalIntegrable (continuousOn_const.div
      (by unfold denom; fun_prop) (fun t ht => (hpos t ht).ne'))
  refine ⟨hi, ?_⟩
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => -w * log (denom p q s)) (kernel w p q t) t := by
    intro t ht
    have d : HasDerivAt (denom p q) (q - p) t := by
      convert! (((hasDerivAt_id' t).const_sub 1).mul_const p).add
        ((hasDerivAt_id' t).mul_const q) using 1
      ring
    convert! ((d.log (hpos t ht).ne').const_mul (-w)) using 1
    unfold kernel
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [denom]
  ring

private def score (p q t : ℝ) (u z : ℂ) :=
  2 * p * (z * star u).re - p * Complex.normSq u - denom p q t * Complex.normSq z

private theorem best_score {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : t ∈ Ioo (0 : ℝ) 1)
    (u z : ℂ) :
    score p q t u z ≤ t * kernel (p * Complex.normSq u) p q t ∧
    score p q t u ((↑(p / denom p q t) : ℂ) * u) =
      t * kernel (p * Complex.normSq u) p q t := by
  by_cases h : 0 < denom p q t
  · have key (x : ℂ) :
        score p q t u x * denom p q t +
          Complex.normSq ((denom p q t : ℂ) * x - (p : ℂ) * u) =
          t * (p * Complex.normSq u * (p - q)) := by
      simp only [score, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
        Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, denom]
      ring
    unfold kernel
    rw [← mul_div_assoc, le_div_iff₀ h, eq_div_iff h.ne']
    constructor
    · rw [← key z]
      exact le_add_of_nonneg_right (Complex.normSq_nonneg _)
    · have hz : (denom p q t : ℂ) * ((↑(p / denom p q t) : ℂ) * u) = (p : ℂ) * u := by
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ h.ne']
      simpa only [hz, sub_self, map_zero, add_zero] using key ((↑(p / denom p q t) : ℂ) * u)
  · have ha := mul_nonneg (sub_nonneg.mpr ht.2.le) hp
    have hb := mul_nonneg ht.1.le hq
    unfold denom at h
    have hp0 : p = 0 := by
      by_contra hn
      exact h (add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr ht.2) (lt_of_le_of_ne hp (Ne.symm hn))) hb)
    have hq0 : q = 0 := by
      by_contra hn
      exact h (add_pos_of_nonneg_of_pos ha (mul_pos ht.1 (lt_of_le_of_ne hq (Ne.symm hn))))
    simp [score, kernel, denom, hp0, hq0]

variable {N A B C : Type*} [Fintype N] [DecidableEq N] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

private def diagR (p : N → ℝ) : Matrix N N ℂ := diagonal (fun i => (p i : ℂ))

private def rot (U V X : Matrix N N ℂ) := Uᴴ * X * V

private theorem trace_pair (U V X Y : Matrix N N ℂ) (hv : V * Vᴴ = 1) (p : N → ℝ) :
    ((U * diagR p * Uᴴ * (X * Yᴴ)).trace).re =
      ∑ i, ∑ j, p i * (rot U V X i j * star (rot U V Y i j)).re := by
  have eq : (U * diagR p * Uᴴ * (X * Yᴴ)).trace =
      (diagR p * (rot U V X * (rot U V Y)ᴴ)).trace := by
    simp only [rot, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [mul_assoc U (diagR p), mul_assoc U, trace_mul_comm U]
    simp only [mul_assoc, ← mul_assoc V Vᴴ, hv, one_mul]
  rw [eq, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, diagR, diagonal_mul]
  simp only [Matrix.mul_apply, conjTranspose_apply,
    Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum]

/-- A quadratic function of the test matrix X. With σ = I ⊗ ρB, its maximum
divided by t integrates to the negative conditional entropy in natural units. -/
def quadraticTest (ρ σ : Matrix N N ℂ) (t : ℝ) (X : Matrix N N ℂ) :=
  2 * (ρ * X).trace.re - ρ.trace.re -
    ((1 - t) * (ρ * (X * Xᴴ)).trace.re + t * (σ * (Xᴴ * X)).trace.re)

private theorem test_eq (U V X : Matrix N N ℂ) (hu : U * Uᴴ = 1) (hv : V * Vᴴ = 1)
    (p q : N → ℝ) (t : ℝ) :
    quadraticTest (U * diagR p * Uᴴ) (V * diagR q * Vᴴ) t X =
      ∑ i, ∑ j, score (p i) (q j) t (rot U V 1 i j) (rot U V X i j) := by
  have a := trace_pair U V X 1 hv p
  have b := trace_pair U V 1 1 hv p
  have c := trace_pair U V X X hv p
  have d := trace_pair V U Xᴴ Xᴴ hu q
  have flip : rot V U Xᴴ = (rot U V X)ᴴ := by simp [rot, Matrix.mul_assoc]
  rw [flip, conjTranspose_conjTranspose, Finset.sum_comm] at d
  simp only [conjTranspose_one, Matrix.mul_one] at a b
  unfold quadraticTest
  rw [a, b, c, d]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [score, denom, conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_conj]
  ring

private def rate (p q : N → ℝ) (W : Matrix N N ℂ) (t : ℝ) :=
  ∑ i, ∑ j, kernel (p i * Complex.normSq (W i j)) (p i) (q j) t

private theorem test_max (U V : Matrix N N ℂ) (hu : U * Uᴴ = 1) (hu' : Uᴴ * U = 1)
    (hv : V * Vᴴ = 1) (hv' : Vᴴ * V = 1) (p q : N → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    IsGreatest (Set.range (quadraticTest (U * diagR p * Uᴴ) (V * diagR q * Vᴴ) t))
      (t * rate p q (rot U V 1) t) := by
  unfold rate
  simp only [Finset.mul_sum]
  constructor
  · let Z : Matrix N N ℂ := Matrix.of fun i j =>
      (↑(p i / denom (p i) (q j) t) : ℂ) * rot U V 1 i j
    refine ⟨U * Z * Vᴴ, ?_⟩
    have inv : rot U V (U * Z * Vᴴ) = Z := by
      unfold rot
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu', Matrix.one_mul,
        Matrix.mul_assoc, hv', Matrix.mul_one]
    rw [test_eq U V _ hu hv, inv]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (best_score (hp i) (hq j) ht (rot U V 1 i j) 0).2
  · rintro _ ⟨X, rfl⟩
    rw [test_eq U V _ hu hv]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      (best_score (hp i) (hq j) ht _ _).1

private theorem trace_weights (U V : Matrix N N ℂ) (hv : V * Vᴴ = 1) (hv' : Vᴴ * V = 1)
    (p g : N → ℝ) :
    ((U * diagR p * Uᴴ * (V * diagR g * Vᴴ)).trace).re =
      ∑ i, ∑ j, p i * Complex.normSq (rot U V 1 i j) * g j := by
  have h := trace_pair U V (V * diagR g * Vᴴ) 1 hv p
  have e : rot U V (V * diagR g * Vᴴ) = rot U V 1 * diagR g := by
    simp only [rot, Matrix.mul_one, Matrix.mul_assoc, hv']
  rw [e, conjTranspose_one, Matrix.mul_one] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [diagR, Matrix.mul_diagonal, mul_right_comm, Complex.star_def, Complex.mul_conj,
    ← Complex.ofReal_mul, Complex.ofReal_re, mul_assoc]

private theorem diag_trace (U : Matrix N N ℂ) (hu : Uᴴ * U = 1) (p g : N → ℝ) :
    (U * diagR p * Uᴴ * (U * diagR g * Uᴴ)).trace.re = ∑ i, p i * g i := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Uᴴ U, hu, Matrix.mul_one,
    trace_mul_cycle, ← Matrix.mul_assoc Uᴴ U, hu, Matrix.one_mul]
  simp only [diagR, Matrix.trace, Complex.re_sum, diag_apply, diagonal_mul, diagonal_apply_eq,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem lift_diag (U : Matrix B B ℂ) (p : B → ℝ) :
    let V := (1 : Matrix A A ℂ) ⊗ₖ U
    V * diagR (fun j => p j.2) * Vᴴ = (1 : Matrix A A ℂ) ⊗ₖ (U * diagR p * Uᴴ) := by
  have d : diagR (fun j : A × B => p j.2) = (1 : Matrix A A ℂ) ⊗ₖ diagR p := by
    rw [← Matrix.diagonal_one, diagR, diagR, Matrix.diagonal_kronecker_diagonal]
    simp only [one_mul]
  dsimp only
  rw [d, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]

private theorem column_weights (U : Matrix (A × B) (A × B) ℂ) (T : Matrix B B ℂ)
    (ht : T * Tᴴ = 1) (ht' : Tᴴ * T = 1) (p : A × B → ℝ) (q : B → ℝ)
    (h : ptraceA (U * diagR p * Uᴴ) = T * diagR q * Tᴴ) (g : B → ℝ) :
    let V := (1 : Matrix A A ℂ) ⊗ₖ T
    ∑ i, ∑ j, p i * Complex.normSq (rot U V 1 i j) * g j.2 = ∑ b, q b * g b := by
  intro V
  have hv : V * Vᴴ = 1 := by
    unfold V
    rw [conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, ht, Matrix.one_mul, one_kronecker_one]
  have hv' : Vᴴ * V = 1 := by
    unfold V
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ht',
      Matrix.one_mul, one_kronecker_one]
  rw [← trace_weights U V hv hv' p (fun j => g j.2), lift_diag, reduced_state,
    h, diag_trace T ht']

private theorem row_weights (U V : Matrix N N ℂ) (hu : Uᴴ * U = 1) (hv : V * Vᴴ = 1)
    (p : N → ℝ) :
    ∑ i, ∑ j, p i * Complex.normSq (rot U V 1 i j) * log (p i) = ∑ i, p i * log (p i) := by
  have e : rot U V 1 * (rot U V 1)ᴴ = 1 := by
    simp only [rot, Matrix.mul_one, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ, hv, Matrix.one_mul, hu]
  refine Finset.sum_congr rfl fun i _ => ?_
  have r := congrArg (fun M : Matrix N N ℂ => (M i i).re) e
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.re_sum, Complex.ofReal_re, one_apply_eq, Complex.one_re] at r
  rw [← Finset.sum_mul, ← Finset.mul_sum, r, mul_one]

omit [DecidableEq A] [DecidableEq B] in
private theorem weight_support (W : Matrix (A × B) (A × B) ℂ) (p : A × B → ℝ) (q : B → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (col : ∀ g : B → ℝ, ∑ i, ∑ j, p i * Complex.normSq (W i j) * g j.2 = ∑ b, q b * g b)
    (i j : A × B) (h : p i * Complex.normSq (W i j) ≠ 0) : p i ≠ 0 ∧ q j.2 ≠ 0 := by
  refine ⟨left_ne_zero_of_mul h, ?_⟩
  intro hz
  let g := fun b => if q b = 0 then (1 : ℝ) else 0
  have hg : ∑ b, q b * g b = 0 := by
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases e : q b = 0 <;> simp [g, e]
  have hn (a b : A × B) : 0 ≤ p a * Complex.normSq (W a b) * g b.2 :=
    mul_nonneg (mul_nonneg (hp a) (Complex.normSq_nonneg _)) (by unfold g; split <;> simp)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => Finset.sum_nonneg fun b _ => hn a b)).mp ((col g).trans hg) i (Finset.mem_univ i)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hn i b)).mp hi j (Finset.mem_univ j)
  exact h (by simpa [g, hz] using hj)

private theorem sum_int {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (h : ∀ i, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun t => ∑ i, f i t) volume 0 1 := by
  simpa only [← Finset.sum_apply] using IntervalIntegrable.sum Finset.univ (fun i _ => h i)

omit [DecidableEq A] [DecidableEq B] in
private theorem rate_integral (W : Matrix (A × B) (A × B) ℂ) (p : A × B → ℝ) (q : B → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (row : ∑ i, ∑ j, p i * Complex.normSq (W i j) * log (p i) = ∑ i, p i * log (p i))
    (col : ∀ g : B → ℝ, ∑ i, ∑ j, p i * Complex.normSq (W i j) * g j.2 = ∑ b, q b * g b) :
    IntervalIntegrable (rate p (fun j => q j.2) W) volume 0 1 ∧
    (∫ t in (0 : ℝ)..1, rate p (fun j => q j.2) W t) =
      (∑ i, p i * log (p i)) - ∑ b, q b * log (q b) := by
  have cell (i j : A × B) :=
    kernel_integral (hp i) (hq j.2) (weight_support W p q hp col i j)
  let f := fun i j => kernel (p i * Complex.normSq (W i j)) (p i) (q j.2)
  have hi (i) := sum_int (f i) (fun j => (cell i j).1)
  refine ⟨sum_int (fun i t => ∑ j, f i j t) hi, ?_⟩
  unfold rate
  rw [intervalIntegral.integral_finsetSum (f := fun i t => ∑ j, f i j t) (fun i _ => hi i),
    ← row, ← col (fun b => log (q b)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (f := f i) (fun j _ => (cell i j).1),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (cell i j).2.trans (mul_sub _ _ _)

private theorem spectral {ρ : Matrix N N ℂ} (h : ρ.PosSemidef) :
    ∃ U : Matrix N N ℂ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      ρ = U * diagR h.isHermitian.eigenvalues * Uᴴ := by
  let u := h.isHermitian.eigenvectorUnitary
  refine ⟨u, Unitary.coe_mul_star_self u, Unitary.coe_star_mul_self u, ?_⟩
  exact h.isHermitian.spectral_theorem

/-- The conditional entropy as an integral of maxima over all complex test matrices.
The formula holds at arbitrary rank and does not require trace normalization. -/
theorem conditional_entropy_variational (k : ℝ) {ρ : Matrix (A × B) (A × B) ℂ}
    (h : ρ.PosSemidef) :
    ∃ f : ℝ → ℝ, IntervalIntegrable f volume 0 1 ∧
      vonNeumann k (ptraceA ρ) - vonNeumann k ρ = k * ∫ t in (0 : ℝ)..1, f t ∧
      ∀ t ∈ Ioo (0 : ℝ) 1,
        IsGreatest (Set.range (quadraticTest ρ ((1 : Matrix A A ℂ) ⊗ₖ ptraceA ρ) t))
          (t * f t) := by
  have hb := ptraceA_posSemidef h
  obtain ⟨U, hu, hu', eu⟩ := spectral h
  obtain ⟨T, ht, ht', et⟩ := spectral hb
  let V := (1 : Matrix A A ℂ) ⊗ₖ T
  let p := h.isHermitian.eigenvalues
  let q := hb.isHermitian.eigenvalues
  have hv : V * Vᴴ = 1 := by
    unfold V
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ht,
      Matrix.one_mul, one_kronecker_one]
  have hv' : Vᴴ * V = 1 := by
    unfold V
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ht',
      Matrix.one_mul, one_kronecker_one]
  have col := column_weights U T ht ht' p q ((congrArg ptraceA eu.symm).trans et)
  have hi := rate_integral (rot U V 1) p q h.eigenvalues_nonneg hb.eigenvalues_nonneg
    (row_weights U V hu' hv p) col
  refine ⟨_, hi.1, ?_, ?_⟩
  · rw [hi.2, vonNeumann_eq_shannon k hb, vonNeumann_eq_shannon k h]
    unfold shannon p q
    ring
  · intro t htm
    have hm := test_max U V hu hu' hv hv' p (fun j => q j.2) h.eigenvalues_nonneg
      (fun j => hb.eigenvalues_nonneg j.2) htm
    have ev : V * diagR (fun j => q j.2) * Vᴴ = (1 : Matrix A A ℂ) ⊗ₖ ptraceA ρ :=
      (lift_diag T q).trans (congrArg (fun M => (1 : Matrix A A ℂ) ⊗ₖ M) et.symm)
    rw [ev, show U * diagR p * Uᴴ = ρ from eu.symm] at hm
    exact hm

/-- Trace out the last system of A ⊗ (B ⊗ C), retaining A ⊗ B. -/
def discardC (ρ : Matrix (A × B × C) (A × B × C) ℂ) :=
  let e := Equiv.prodAssoc A B C
  ptraceB (ρ.submatrix e e)

omit [DecidableEq A] [DecidableEq B] in
private theorem discardC_pos {ρ : Matrix (A × B × C) (A × B × C) ℂ} (h : ρ.PosSemidef) :
    (discardC ρ).PosSemidef :=
  ptraceB_posSemidef (h.submatrix (Equiv.prodAssoc A B C))

omit [DecidableEq A] [Fintype B] [DecidableEq B] [DecidableEq C] in
/-- Tracing out A and C gives the same state of B in either order. -/
theorem discardC_commute (ρ : Matrix (A × B × C) (A × B × C) ℂ) :
    ptraceA (discardC ρ) = ptraceB (ptraceA ρ) := by
  ext i j
  simp only [discardC, ptraceA_apply, ptraceB_apply, submatrix_apply, Equiv.prodAssoc_apply]
  rw [Finset.sum_comm]

omit [Fintype A] [Fintype B] [DecidableEq B] [DecidableEq C] in
private theorem discardC_tensor (σ : Matrix (B × C) (B × C) ℂ) :
    discardC ((1 : Matrix A A ℂ) ⊗ₖ σ) = (1 : Matrix A A ℂ) ⊗ₖ ptraceB σ := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [discardC, ptraceB_apply, submatrix_apply, Equiv.prodAssoc_apply,
    kronecker_apply, Finset.mul_sum]

private def extendC (X : Matrix (A × B) (A × B) ℂ) : Matrix (A × B × C) (A × B × C) ℂ :=
  let e := (Equiv.prodAssoc A B C).symm
  (X ⊗ₖ (1 : Matrix C C ℂ)).submatrix e e

omit [DecidableEq A] [DecidableEq B] in
private theorem extendC_mul (X Y : Matrix (A × B) (A × B) ℂ) :
    extendC (C := C) X * extendC Y = extendC (X * Y) := by
  unfold extendC
  dsimp only
  rw [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] in
private theorem extendC_star (X : Matrix (A × B) (A × B) ℂ) :
    (extendC (C := C) X)ᴴ = extendC Xᴴ := by
  simp only [extendC, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem trace_assoc (ρ : Matrix (A × B × C) (A × B × C) ℂ) :
    let e := Equiv.prodAssoc A B C
    (ρ.submatrix e e).trace = ρ.trace :=
  (Equiv.prodAssoc A B C).sum_comp (fun i => ρ i i)

omit [DecidableEq A] [DecidableEq B] in
private theorem trace_extend (ρ : Matrix (A × B × C) (A × B × C) ℂ)
    (X : Matrix (A × B) (A × B) ℂ) :
    (ρ * extendC X).trace = (discardC ρ * X).trace := by
  let e := Equiv.prodAssoc A B C
  rw [← trace_assoc (ρ * extendC X), discardC, ← reduced_state_alice,
    ← submatrix_mul_equiv ρ (extendC X) e e e]
  simp only [e, extendC, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]

omit [DecidableEq A] [DecidableEq B] in
private theorem test_lift (ρ σ : Matrix (A × B × C) (A × B × C) ℂ) (t : ℝ)
    (X : Matrix (A × B) (A × B) ℂ) :
    quadraticTest ρ σ t (extendC X) = quadraticTest (discardC ρ) (discardC σ) t X := by
  have htr : (discardC ρ).trace = ρ.trace := by
    rw [discardC, ptraceB_trace, trace_assoc]
  rw [quadraticTest, quadraticTest, extendC_star, extendC_mul, extendC_mul, trace_extend,
    trace_extend, trace_extend, htr]

/-- Strong subadditivity on arbitrary finite systems, including singular states.
The positive semidefinite matrix need not be normalized. Every test on AB
extends to one on ABC, so the maximum can only increase. -/
theorem strong_subadditivity (k : ℝ) (hk : 0 ≤ k)
    {ρ : Matrix (A × B × C) (A × B × C) ℂ} (h : ρ.PosSemidef) :
    vonNeumann k ρ + vonNeumann k (ptraceB (ptraceA ρ)) ≤
      vonNeumann k (discardC ρ) + vonNeumann k (ptraceA ρ) := by
  obtain ⟨f, hf, ef, mf⟩ := conditional_entropy_variational k h
  obtain ⟨g, hg, eg, mg⟩ := conditional_entropy_variational k (discardC_pos h)
  have hle : (∫ t in (0 : ℝ)..1, g t) ≤ ∫ t in (0 : ℝ)..1, f t := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hg hf ?_
    intro t ht
    refine le_of_mul_le_mul_left ((mg t ht).mono (mf t ht) ?_) ht.1
    rintro _ ⟨X, rfl⟩
    refine ⟨extendC X, ?_⟩
    rw [test_lift, discardC_tensor, discardC_commute]
  rw [discardC_commute] at eg
  have hi := mul_le_mul_of_nonneg_left hle hk
  rw [← eg, ← ef] at hi
  linarith

end

end FromAxioms.StrongSubadditivity
