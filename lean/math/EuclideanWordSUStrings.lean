import math.EuclideanWordBosons

/-!
# SU(N) gauge theory on a torus at large N: Gross and Taylor's setting

Gross and Taylor stated their string expansion for SU(N). The irreducible representations of SU(N)
are the U(N) highest weights up to a common shift of all entries. We take the representatives whose
last entry is zero, the Young diagrams with fewer than `N` rows. In the normalization of row 7l the
quadratic Casimir of SU(N) is the U(N) Casimir minus the square of the U(1) charge over `N`:

  `C₂(w) = ∑ᵢ wᵢ (wᵢ + N - 1 - 2i) - (∑ᵢ wᵢ)² / N`,

and Migdal's partition function on a torus is `torusZSU N t = ∑_w e^{-t C₂(w)/(2N)}`, with
`t = λ · area`. For `N = 2` this is the torus partition function of the SU(2) theory of rows 7f,
7j and 7k at `τ = t/4` (`torusZSU_two`).

As `N → ∞` the partition function converges to

  `(∑ₙ p(n) e^{-n t/2})² = φ(t/2)⁻²`,

the sum over covering maps of the torus in both orientations, without the U(1) charge of the U(N)
theory. This is the leading term of Gross and Taylor's expansion.

The proof follows row 7l. A representative is written relative to its middle row, which removes the
charge, and the bound `C₂ ≥ (N/2)(|λ| + |μ|)` again holds uniformly in `N`. The subtracted square of
the charge is controlled by the Cauchy–Schwarz inequality `|λ|² ≤ A ∑ λᵢ²` for a diagram with `A`
rows, together with Chebyshev's inequality. Migdal's formula and Weyl's classification are inputs,
as in row 7l.
-/
namespace Theory.EuclideanWord.Strings
noncomputable section
set_option autoImplicit false

open Filter Topology Finset
open scoped Nat Real

/-! ## Migdal's partition function for SU(N) -/

/-- The quadratic Casimir of SU(N) on the highest weight `w`, normalized like `casimir`: the U(N)
Casimir minus the square of the U(1) charge over `N`. -/
def casimirSU (N : ℕ) (w : Fin N → ℤ) : ℝ := (casimir N w : ℝ) - ((∑ i, w i : ℤ) : ℝ) ^ 2 / N

/-- Migdal's partition function of SU(N) on a torus, `t = λ · area`. The irreducible
representations are the highest weights whose last entry is zero. -/
def torusZSU (N : ℕ) (t : ℝ) : ℝ :=
  ∑' w : {w : Weight N // entry w.1 (N - 1) = 0}, Real.exp (-(t / (2 * N) * casimirSU N w.1.1))

/-- The SU(N) Casimir of a sequence, read on its first `N` entries. -/
def casimirSUseq (N : ℕ) (v : ℕ → ℤ) : ℝ :=
  (casimirN N v : ℝ) - ((∑ i ∈ range N, v i : ℤ) : ℝ) ^ 2 / N

theorem sum_entry (N : ℕ) (w : Fin N → ℤ) : ∑ i, w i = ∑ i ∈ range N, entry w i := by
  rw [← Fin.sum_univ_eq_sum_range (entry w) N]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [entry, dite_eq_left i.isLt]

theorem casimirSU_entry (N : ℕ) (w : Fin N → ℤ) : casimirSU N w = casimirSUseq N (entry w) := by
  rw [casimirSU, casimirSUseq, casimir_entry, sum_entry]

theorem casimirN_shift (N : ℕ) (v : ℕ → ℤ) (c : ℤ) :
    casimirN N (fun i => v i - c) = casimirN N v - 2 * c * ∑ i ∈ range N, v i + N * c ^ 2 := by
  have h0 : ∑ i ∈ range N, ((N : ℤ) - 1 - 2 * i) = 0 := by rw [sum_lin]; ring
  have e1 : casimirN N (fun i => v i - c) = ∑ i ∈ range N, (v i * (v i + N - 1 - 2 * (i : ℤ)) +
      (c ^ 2 - 2 * c * v i) - c * ((N : ℤ) - 1 - 2 * i)) := by
    show ∑ i ∈ range N, (v i - c) * ((v i - c) + N - 1 - 2 * (i : ℤ)) = _
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h0,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← Finset.mul_sum, casimirN,
    nsmul_eq_mul]
  ring

/-- The SU(N) Casimir does not change when every entry is shifted by the same integer. -/
theorem casimirSUseq_shift {N : ℕ} (hN : 1 ≤ N) (v : ℕ → ℤ) (c : ℤ) :
    casimirSUseq N (fun i => v i - c) = casimirSUseq N v := by
  have hs : ∑ i ∈ range N, (v i - c) = ∑ i ∈ range N, v i - N * c := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  show (casimirN N (fun i => v i - c) : ℝ) - ((∑ i ∈ range N, (v i - c) : ℤ) : ℝ) ^ 2 / N =
    (casimirN N v : ℝ) - ((∑ i ∈ range N, v i : ℤ) : ℝ) ^ 2 / N
  rw [casimirN_shift, hs]
  generalize ∑ i ∈ range N, v i = S
  generalize casimirN N v = X
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hNN : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN'
  push_cast
  linear_combination (2 * (c : ℝ) * (S : ℝ) - (N : ℝ) * (c : ℝ) ^ 2) * hNN

theorem casimirSUseq_congr {N : ℕ} {u v : ℕ → ℤ} (h : ∀ i < N, u i = v i) :
    casimirSUseq N u = casimirSUseq N v := by
  rw [casimirSUseq, casimirSUseq, casimirN_congr h,
    Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.mp hi)]

/-! ## The SU(N) Casimir relative to the middle row -/

theorem assemble_charge (A B : ℕ) (m : ℤ) (δ δ' : Diagram) (i : ℕ) :
    assemble A B (m, δ, δ') i = m + assemble A B (0, δ, δ') i := by
  rw [assemble_mk, assemble_mk]
  split_ifs <;> ring

theorem sum_assemble (A B : ℕ) (m : ℤ) (δ δ' : Diagram) :
    ∑ i ∈ range (A + 1 + B), assemble A B (m, δ, δ') i =
      ((A + 1 + B : ℕ) : ℤ) * m + ∑ i ∈ range A, (row A δ i : ℤ) -
        ∑ j ∈ range B, (row B δ' j : ℤ) := by
  rw [sum_split]
  have h1 : ∑ i ∈ range A, assemble A B (m, δ, δ') i = ∑ i ∈ range A, (m + row A δ i) :=
    Finset.sum_congr rfl fun i hi => assemble_low m δ δ' (Finset.mem_range.mp hi).le
  have h2 : ∑ j ∈ range B, assemble A B (m, δ, δ') (A + B - j) =
      ∑ j ∈ range B, (m - row B δ' j) :=
    Finset.sum_congr rfl fun j hj => assemble_high m δ δ' (Finset.mem_range.mp hj).le
  rw [h1, h2, assemble_low m δ δ' le_rfl, row_of_le δ le_rfl, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, Finset.card_range,
    Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- `N` times the SU(N) Casimir of a weight with zero middle row is at least
`N (1 + min A B)(|λ| + |μ|)`. -/
theorem casimirSU_lower (A B : ℕ) (δ δ' : Diagram) :
    ((A + 1 + B : ℕ) : ℤ) * ((1 + min A B : ℕ) : ℤ) *
        (∑ i ∈ range A, (row A δ i : ℤ) + ∑ j ∈ range B, (row B δ' j : ℤ)) ≤
      ((A + 1 + B : ℕ) : ℤ) * casimirN (A + 1 + B) (assemble A B (0, δ, δ')) -
        (∑ i ∈ range (A + 1 + B), assemble A B (0, δ, δ') i) ^ 2 := by
  rw [casimir_assemble, sum_assemble]
  simp only [zero_add, zero_sub, neg_sq, mul_zero]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hcA : ((1 + min A B : ℕ) : ℤ) ≤ 1 + A := by push_cast; omega
  have hcB : ((1 + min A B : ℕ) : ℤ) ≤ 1 + B := by push_cast; omega
  have hSA : 0 ≤ ∑ i ∈ range A, (row A δ i : ℤ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hSB : 0 ≤ ∑ j ∈ range B, (row B δ' j : ℤ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hQA : 0 ≤ ∑ i ∈ range A, (row A δ i : ℤ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQB : 0 ≤ ∑ j ∈ range B, (row B δ' j : ℤ) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have p2 : ((B : ℤ) + 1) * ∑ i ∈ range A, (row A δ i : ℤ) ≤
      ∑ i ∈ range A, ((A : ℤ) + B - 2 * i) * row A δ i := by
    have h : 0 ≤ ∑ i ∈ range A, ((A : ℤ) - 1 - 2 * i) * row A δ i :=
      cheb_sum (fun i => (row A δ i : ℤ))
        (fun a b hab => Nat.cast_le.mpr (row_anti A δ hab)) A
    have e : ∑ i ∈ range A, ((A : ℤ) + B - 2 * i) * row A δ i =
        ∑ i ∈ range A, ((A : ℤ) - 1 - 2 * i) * row A δ i +
          ((B : ℤ) + 1) * ∑ i ∈ range A, (row A δ i : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    linarith
  have p3 : ((A : ℤ) + 1) * ∑ j ∈ range B, (row B δ' j : ℤ) ≤
      ∑ j ∈ range B, ((A : ℤ) + B - 2 * j) * row B δ' j := by
    have h : 0 ≤ ∑ j ∈ range B, ((B : ℤ) - 1 - 2 * j) * row B δ' j :=
      cheb_sum (fun j => (row B δ' j : ℤ))
        (fun a b hab => Nat.cast_le.mpr (row_anti B δ' hab)) B
    have e : ∑ j ∈ range B, ((A : ℤ) + B - 2 * j) * row B δ' j =
        ∑ j ∈ range B, ((B : ℤ) - 1 - 2 * j) * row B δ' j +
          ((A : ℤ) + 1) * ∑ j ∈ range B, (row B δ' j : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    linarith
  have cs1 : (∑ i ∈ range A, (row A δ i : ℤ)) ^ 2 ≤ A * ∑ i ∈ range A, (row A δ i : ℤ) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := range A) (f := fun i => (row A δ i : ℤ))
    rwa [Finset.card_range] at h
  have cs2 : (∑ j ∈ range B, (row B δ' j : ℤ)) ^ 2 ≤
      B * ∑ j ∈ range B, (row B δ' j : ℤ) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := range B) (f := fun j => (row B δ' j : ℤ))
    rwa [Finset.card_range] at h
  have hn : ((A + 1 + B : ℕ) : ℤ) = (A : ℤ) + 1 + B := by push_cast; ring
  rw [hn]
  have n0 : (0 : ℤ) ≤ (A : ℤ) + 1 + B := by positivity
  have i1 : ((A : ℤ) + 1 + B) * (((1 + min A B : ℕ) : ℤ) * ∑ i ∈ range A, (row A δ i : ℤ)) ≤
      ((A : ℤ) + 1 + B) * ∑ i ∈ range A, ((A : ℤ) + B - 2 * i) * row A δ i := by
    refine mul_le_mul_of_nonneg_left ?_ n0
    calc ((1 + min A B : ℕ) : ℤ) * ∑ i ∈ range A, (row A δ i : ℤ)
        ≤ ((B : ℤ) + 1) * ∑ i ∈ range A, (row A δ i : ℤ) :=
          mul_le_mul_of_nonneg_right (by linarith) hSA
      _ ≤ _ := p2
  have i2 : ((A : ℤ) + 1 + B) * (((1 + min A B : ℕ) : ℤ) * ∑ j ∈ range B, (row B δ' j : ℤ)) ≤
      ((A : ℤ) + 1 + B) * ∑ j ∈ range B, ((A : ℤ) + B - 2 * j) * row B δ' j := by
    refine mul_le_mul_of_nonneg_left ?_ n0
    calc ((1 + min A B : ℕ) : ℤ) * ∑ j ∈ range B, (row B δ' j : ℤ)
        ≤ ((A : ℤ) + 1) * ∑ j ∈ range B, (row B δ' j : ℤ) :=
          mul_le_mul_of_nonneg_right (by linarith) hSB
      _ ≤ _ := p3
  have i3 : (A : ℤ) * ∑ i ∈ range A, (row A δ i : ℤ) ^ 2 ≤
      ((A : ℤ) + 1 + B) * ∑ i ∈ range A, (row A δ i : ℤ) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℤ) B]) hQA
  have i4 : (B : ℤ) * ∑ j ∈ range B, (row B δ' j : ℤ) ^ 2 ≤
      ((A : ℤ) + 1 + B) * ∑ j ∈ range B, (row B δ' j : ℤ) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℤ) A]) hQB
  have i5 : 0 ≤ (∑ i ∈ range A, (row A δ i : ℤ)) * ∑ j ∈ range B, (row B δ' j : ℤ) :=
    mul_nonneg hSA hSB
  linarith

/-! ## The partition function as a sum over pairs of diagrams -/

open Classical in
/-- The summand of Migdal's sum for SU(N), indexed by the two diagrams of a weight with zero middle
row. It vanishes unless both diagrams fit beside the middle row. -/
def summandSU (N : ℕ) (t : ℝ) (d : Diagram × Diagram) : ℝ :=
  if Fits (up N) d.1 ∧ Fits (down N) d.2 then
    Real.exp (-(t / (2 * N) * casimirSUseq N (assemble (up N) (down N) (0, d.1, d.2))))
  else 0

theorem summandSU_of_fits {N : ℕ} {t : ℝ} {δ δ' : Diagram} (h1 : Fits (up N) δ)
    (h2 : Fits (down N) δ') : summandSU N t (δ, δ') =
      Real.exp (-(t / (2 * N) * casimirSUseq N (assemble (up N) (down N) (0, δ, δ')))) :=
  ite_eq_left ⟨h1, h2⟩

theorem summandSU_of_fits' {N : ℕ} {t : ℝ} {d : Diagram × Diagram} (h1 : Fits (up N) d.1)
    (h2 : Fits (down N) d.2) : summandSU N t d =
      Real.exp (-(t / (2 * N) * casimirSUseq N (assemble (up N) (down N) (0, d.1, d.2)))) :=
  ite_eq_left ⟨h1, h2⟩

theorem summandSU_of_not_fits {N : ℕ} {t : ℝ} {d : Diagram × Diagram}
    (h : ¬ (Fits (up N) d.1 ∧ Fits (down N) d.2)) : summandSU N t d = 0 :=
  ite_eq_right h

/-- The two diagrams of an SU(N) highest weight, read relative to its middle row. -/
def diagMap (N : ℕ) (w : {w : Weight N // entry w.1 (N - 1) = 0}) : Diagram × Diagram :=
  (sectorMap N w.1).2

theorem diagMap_injective {N : ℕ} (hN : 1 ≤ N) : Function.Injective (diagMap N) := by
  intro w₁ w₂ h
  have h' : (sectorMap N w₁.1).2 = (sectorMap N w₂.1).2 := h
  have key : ∀ w : {w : Weight N // entry w.1 (N - 1) = 0}, (sectorMap N w.1).1 +
      assemble (up N) (down N) (0, (sectorMap N w.1).2.1, (sectorMap N w.1).2.2) (N - 1) = 0 := by
    intro w
    have e := (assemble_sectorMap hN w.1 (show N - 1 < N by omega)).trans w.2
    exact (assemble_charge (up N) (down N) (sectorMap N w.1).1 (sectorMap N w.1).2.1
      (sectorMap N w.1).2.2 (N - 1)).symm.trans e
  have hm : (sectorMap N w₁.1).1 = (sectorMap N w₂.1).1 := by
    have k1 := key w₁
    have k2 := key w₂
    rw [h'] at k1
    linarith
  exact Subtype.ext (sectorMap_injective hN (Prod.ext hm h'))

theorem summandSU_support {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    Function.support (summandSU N t) ⊆ Set.range (diagMap N) := by
  intro d hd
  have hfit : Fits (up N) d.1 ∧ Fits (down N) d.2 := by
    by_contra h
    exact hd (summandSU_of_not_fits h)
  have hNe := up_down hN
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = -assemble (up N) (down N) (0, d.1, d.2) (N - 1) := ⟨_, rfl⟩
  have hu : entry (fun i : Fin N => assemble (up N) (down N) (c, d.1, d.2) i) (N - 1) = 0 := by
    rw [entry, dite_eq_left (show N - 1 < N by omega)]
    show assemble (up N) (down N) (c, d.1, d.2) (N - 1) = 0
    rw [assemble_charge, hc]
    ring
  refine ⟨⟨⟨fun i => assemble (up N) (down N) (c, d.1, d.2) i,
    (assemble_antitone _ _ _).comp_monotone fun _ _ hab => hab⟩, hu⟩, ?_⟩
  have e : ∀ i ≤ up N + down N,
      entry (fun i : Fin N => assemble (up N) (down N) (c, d.1, d.2) i) i =
        assemble (up N) (down N) (c, d.1, d.2) i := by
    intro i hi
    rw [entry, dite_eq_left (show i < N by omega)]
  have hs := (sectorOf_congr e).trans (sectorOf_assemble _ _ (c, d.1, d.2) hfit.1 hfit.2)
  show (sectorOf (up N) (down N)
    (entry (fun i : Fin N => assemble (up N) (down N) (c, d.1, d.2) i))).2 = d
  rw [hs]

theorem summandSU_diagMap {N : ℕ} (hN : 1 ≤ N) (t : ℝ)
    (w : {w : Weight N // entry w.1 (N - 1) = 0}) :
    summandSU N t (diagMap N w) = Real.exp (-(t / (2 * N) * casimirSU N w.1.1)) := by
  have e : casimirSUseq N (assemble (up N) (down N) (0, (diagMap N w).1, (diagMap N w).2)) =
      casimirSU N w.1.1 := by
    rw [casimirSU_entry, ← casimirSUseq_shift hN (entry w.1.1) (sectorMap N w.1).1]
    refine casimirSUseq_congr fun i hi => ?_
    show assemble (up N) (down N) (0, (sectorMap N w.1).2.1, (sectorMap N w.1).2.2) i =
      entry w.1.1 i - (sectorMap N w.1).1
    rw [← assemble_sectorMap hN w.1 hi]
    have h := assemble_charge (up N) (down N) (sectorMap N w.1).1 (sectorMap N w.1).2.1
      (sectorMap N w.1).2.2 i
    rw [show assemble (up N) (down N) (sectorMap N w.1) i = _ from h]
    ring
  have h1 : Fits (up N) (diagMap N w).1 := diffs_fits _ _
  have h2 : Fits (down N) (diagMap N w).2 := diffs_fits _ _
  rw [summandSU_of_fits' h1 h2, e]

/-- Migdal's sum for SU(N), reindexed by pairs of diagrams. -/
theorem torusZSU_eq {N : ℕ} (hN : 1 ≤ N) (t : ℝ) : torusZSU N t = ∑' d, summandSU N t d := by
  rw [torusZSU, ← (diagMap_injective hN).tsum_eq (summandSU_support hN t)]
  exact tsum_congr fun w => (summandSU_diagMap hN t w).symm

/-! ## A bound uniform in `N` -/

/-- The bound: `e^{-t/4}` per box. -/
def majorantSU (t : ℝ) (d : Diagram × Diagram) : ℝ :=
  Real.exp (-(t / 4)) ^ size d.1 * Real.exp (-(t / 4)) ^ size d.2

theorem majorantSU_summable {t : ℝ} (ht : 0 < t) : Summable (majorantSU t) := by
  have hy0 : 0 ≤ Real.exp (-(t / 4)) := (Real.exp_pos _).le
  have hy1 : Real.exp (-(t / 4)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hd := diagram_summable hy0 hy1
  have h := Summable.mul_of_nonneg (f := fun δ : Diagram => Real.exp (-(t / 4)) ^ size δ)
    (g := fun δ : Diagram => Real.exp (-(t / 4)) ^ size δ) hd hd
    (fun δ => pow_nonneg hy0 (size δ)) (fun δ => pow_nonneg hy0 (size δ))
  exact h

theorem summandSU_le {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) (d : Diagram × Diagram) :
    ‖summandSU N t d‖ ≤ majorantSU t d := by
  obtain ⟨δ, δ'⟩ := d
  have hmaj : majorantSU t (δ, δ') = Real.exp (-(t / 4 * ((size δ : ℝ) + size δ'))) := by
    rw [majorantSU]
    dsimp only
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    ring
  by_cases h : Fits (up N) δ ∧ Fits (down N) δ'
  · rw [summandSU_of_fits h.1 h.2, Real.norm_of_nonneg (Real.exp_pos _).le, hmaj]
    apply Real.exp_le_exp.mpr
    have hC := casimirSU_lower (up N) (down N) δ δ'
    rw [up_down hN, rows_size_int h.1, rows_size_int h.2,
      min_eq_left (show up N ≤ down N by unfold up down; omega)] at hC
    have hC' : (N : ℝ) * ((1 + up N : ℕ) : ℝ) * ((size δ : ℝ) + size δ') ≤
        (N : ℝ) * (casimirN N (assemble (up N) (down N) (0, δ, δ')) : ℝ) -
          ((∑ i ∈ range N, assemble (up N) (down N) (0, δ, δ') i : ℤ) : ℝ) ^ 2 := by
      exact_mod_cast hC
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hlow : ((1 + up N : ℕ) : ℝ) * ((size δ : ℝ) + size δ') ≤
        casimirSUseq N (assemble (up N) (down N) (0, δ, δ')) := by
      have e : casimirSUseq N (assemble (up N) (down N) (0, δ, δ')) =
          ((N : ℝ) * (casimirN N (assemble (up N) (down N) (0, δ, δ')) : ℝ) -
            ((∑ i ∈ range N, assemble (up N) (down N) (0, δ, δ') i : ℤ) : ℝ) ^ 2) / N := by
        rw [casimirSUseq, sub_div, mul_div_cancel_left₀ _ hN'.ne']
      rw [e, le_div_iff₀ hN']
      linarith
    have hu : (N : ℝ) ≤ 2 * ((1 + up N : ℕ) : ℝ) := by
      have : N ≤ 2 * (1 + up N) := by unfold up; omega
      exact_mod_cast this
    have hX : 0 ≤ (size δ : ℝ) + size δ' := by positivity
    have key : t / 4 ≤ t / (2 * N) * ((1 + up N : ℕ) : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos two_pos hN')]
      nlinarith [mul_le_mul_of_nonneg_left hu ht.le]
    rw [neg_le_neg_iff]
    calc t / 4 * ((size δ : ℝ) + size δ')
        ≤ t / (2 * N) * ((1 + up N : ℕ) : ℝ) * ((size δ : ℝ) + size δ') :=
          mul_le_mul_of_nonneg_right key hX
      _ = t / (2 * N) * (((1 + up N : ℕ) : ℝ) * ((size δ : ℝ) + size δ')) := by ring
      _ ≤ t / (2 * N) * casimirSUseq N (assemble (up N) (down N) (0, δ, δ')) :=
          mul_le_mul_of_nonneg_left hlow (div_nonneg ht.le (mul_pos two_pos hN').le)
  · rw [summandSU_of_not_fits h, norm_zero, hmaj]
    exact (Real.exp_pos _).le

/-! ## The limit -/

/-- The weight of a pair of diagrams in the large-`N` limit: `e^{-t/2}` per box. -/
def limitSU (t : ℝ) (d : Diagram × Diagram) : ℝ :=
  Real.exp (-(t / 2)) ^ size d.1 * Real.exp (-(t / 2)) ^ size d.2

theorem summandSU_tendsto (t : ℝ) (d : Diagram × Diagram) :
    Tendsto (fun N => summandSU N t d) atTop (𝓝 (limitSU t d)) := by
  obtain ⟨δ, δ'⟩ := d
  obtain ⟨L1, h1⟩ := exists_fits δ
  obtain ⟨L2, h2⟩ := exists_fits δ'
  have hδ : Fits (L1 + L2) δ := fits_mono h1 (by omega)
  have hδ' : Fits (L1 + L2) δ' := fits_mono h2 (by omega)
  have hev : ∀ N, 2 * (L1 + L2) + 1 ≤ N → summandSU N t (δ, δ') =
      Real.exp (-(t / 2 * ((size δ : ℝ) + size δ')) -
        t / 2 * ((rem (L1 + L2) δ 0 + rem (L1 + L2) δ' 0 : ℤ) : ℝ) / N +
          t / 2 * ((size δ : ℝ) - size δ') ^ 2 / N / N) := by
    intro N hN
    have hN1 : 1 ≤ N := by omega
    have hu : L1 + L2 ≤ up N := by unfold up; omega
    have hd : L1 + L2 ≤ down N := by unfold down; omega
    rw [summandSU_of_fits (fits_mono hδ hu) (fits_mono hδ' hd)]
    have hcas := casimir_assemble_norm (up N) (down N) 0 δ δ'
    have hsum := sum_assemble (up N) (down N) 0 δ δ'
    rw [up_down hN1, rows_size_int (fits_mono hδ hu), rows_size_int (fits_mono hδ' hd),
      rem_stable hδ hu, rem_stable hδ' hd, neg_zero] at hcas
    rw [up_down hN1, rows_size_int (fits_mono hδ hu), rows_size_int (fits_mono hδ' hd)] at hsum
    rw [casimirSUseq, hcas, hsum]
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hNN : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN'
    congr 1
    push_cast
    linear_combination (-(t / 2 * ((size δ : ℝ) + size δ'))) * hNN
  have h0 : Tendsto (fun N : ℕ =>
      t / 2 * ((rem (L1 + L2) δ 0 + rem (L1 + L2) δ' 0 : ℤ) : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h0' : Tendsto (fun N : ℕ => t / 2 * ((size δ : ℝ) - size δ') ^ 2 / N / N) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).div_atTop tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun _ : ℕ => -(t / 2 * ((size δ : ℝ) + size δ'))) atTop
      (𝓝 (-(t / 2 * ((size δ : ℝ) + size δ')))) := tendsto_const_nhds
  have h3 := (hc.sub h0).add h0'
  rw [sub_zero, add_zero] at h3
  have hlim : limitSU t (δ, δ') = Real.exp (-(t / 2 * ((size δ : ℝ) + size δ'))) := by
    rw [limitSU]
    dsimp only
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    ring
  rw [hlim]
  exact ((Real.continuous_exp.tendsto _).comp h3).congr'
    (eventually_atTop.mpr ⟨2 * (L1 + L2) + 1, fun N hN => (hev N hN).symm⟩)

theorem limitSU_tsum {t : ℝ} (ht : 0 < t) :
    ∑' d, limitSU t d = (ThermalCircle.euler (t / 2))⁻¹ ^ 2 := by
  have hx0 : 0 ≤ Real.exp (-(t / 2)) := (Real.exp_pos _).le
  have hx1 : Real.exp (-(t / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hd := diagram_summable hx0 hx1
  have hdn : Summable fun δ : Diagram => ‖Real.exp (-(t / 2)) ^ size δ‖ :=
    hd.congr fun δ => (Real.norm_of_nonneg (pow_nonneg hx0 _)).symm
  rw [← diagrams_euler (half_pos ht), sq, tsum_mul_tsum_of_summable_norm hdn hdn]
  rfl

/-- At every finite `N ≥ 1` Migdal's sum for SU(N) converges. -/
theorem torusZSU_summable {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    Summable fun w : {w : Weight N // entry w.1 (N - 1) = 0} =>
      Real.exp (-(t / (2 * N) * casimirSU N w.1.1)) := by
  have hs : Summable (summandSU N t) :=
    Summable.of_norm_bounded (majorantSU_summable ht) (summandSU_le hN ht)
  exact (hs.comp_injective (diagMap_injective hN)).congr fun w => summandSU_diagMap hN t w

/-- As `N → ∞`, Migdal's partition function of SU(N) on a torus converges to the inverse square
of the Dedekind product: two free chiral bosons, without the U(1) charge. -/
theorem torusZSU_tendsto {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N => torusZSU N t) atTop (𝓝 ((ThermalCircle.euler (t / 2))⁻¹ ^ 2)) := by
  have key : Tendsto (fun N => ∑' d, summandSU N t d) atTop (𝓝 (∑' d, limitSU t d)) :=
    tendsto_tsum_of_dominated_convergence (majorantSU_summable ht) (summandSU_tendsto t)
      (eventually_atTop.mpr ⟨1, fun N hN d => summandSU_le hN ht d⟩)
  rw [limitSU_tsum ht] at key
  exact key.congr' (eventually_atTop.mpr ⟨1, fun N hN => (torusZSU_eq hN t).symm⟩)

/-- **Gross–Taylor at leading order, for SU(N).** As `N → ∞`, the partition function of SU(N)
Yang–Mills theory on a torus converges to the square of the sum over covering maps of the torus:
free strings with tension `λ/2` in two orientations. -/
theorem gross_taylor_SU {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N => torusZSU N t) atTop
      (𝓝 ((∑' n : ℕ, (Nat.card {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) // Commute p.1 p.2} :
          ℝ) / n ! * Real.exp (-(t / 2)) ^ n) ^ 2)) := by
  have hx0 : 0 ≤ Real.exp (-(t / 2)) := (Real.exp_pos _).le
  have hx1 : Real.exp (-(t / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [← strings_tsum hx0 hx1, diagrams_euler (half_pos ht)]
  exact torusZSU_tendsto ht

/-! ## SU(2) -/

theorem pair_antitone (j : ℕ) : Antitone ![(j : ℤ), 0] := by
  intro a b hab
  have key : ∀ a b : Fin 2, a ≤ b → ![(j : ℤ), 0] b ≤ ![(j : ℤ), 0] a := by
    simp only [Fin.forall_fin_two]
    refine ⟨⟨fun _ => le_rfl, fun _ => ?_⟩, ⟨fun h => absurd h (by decide), fun _ => le_rfl⟩⟩
    simp
  exact key a b hab

/-- The SU(2) highest weights with last entry zero are the pairs `(j, 0)`. -/
def spinEquiv : ℕ ≃ {w : Weight 2 // entry w.1 (2 - 1) = 0} where
  toFun j := ⟨⟨![(j : ℤ), 0], pair_antitone j⟩, rfl⟩
  invFun w := (w.1.1 0).toNat
  left_inv j := by simp
  right_inv w := by
    have h1 : w.1.1 1 = 0 := w.2
    have h0 : 0 ≤ w.1.1 0 := by
      have := w.1.2 (show (0 : Fin 2) ≤ 1 by decide)
      rw [h1] at this
      exact this
    apply Subtype.ext
    apply Subtype.ext
    funext i
    fin_cases i
    · simp [Int.toNat_of_nonneg h0]
    · simp [h1]

/-- For `N = 2` Migdal's sum is the torus partition function of the SU(2) theory of rows 7f, 7j and
7k, with energies `τ j(j+2)/2` at `τ = t/4`. -/
theorem torusZSU_two (t : ℝ) :
    torusZSU 2 t = ∑' j : ℕ, Real.exp (-(t / 4 * ((j : ℝ) * (j + 2) / 2))) := by
  rw [torusZSU, ← spinEquiv.tsum_eq]
  refine tsum_congr fun j => ?_
  have hc : casimirSU 2 ![(j : ℤ), 0] = (j : ℝ) * (j + 2) / 2 := by
    simp [casimirSU, casimir, Fin.sum_univ_succ]
    ring
  show Real.exp (-(t / (2 * ((2 : ℕ) : ℝ)) * casimirSU 2 ![(j : ℤ), 0])) = _
  rw [hc]
  norm_num

end
end Theory.EuclideanWord.Strings
