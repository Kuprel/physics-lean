import FromAxioms.TraceDistance

/-!
# Sharp continuity of von Neumann entropy

For nearby states, read in an eigenbasis of the state whose entropy is
subtracted. Beyond the maximum of the q-ary entropy function, use an
eigenbasis of the difference. A coordinate with no positive excess then
has probability at most one minus the trace distance.
-/

namespace FromAxioms.EntropyContinuity

open Matrix Real Shannon EntropySplitting ClassicalContinuity TraceDistance
open scoped ComplexOrder
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ}

theorem read_one (U : Matrix.unitaryGroup n ℂ) (ha : ρ.trace = 1) :
    ∑ i, readIn U ρ i = 1 := by rw [read_sum, ha, Complex.one_re]

theorem entropy_range (hρ : ρ.PosSemidef) (ha : ρ.trace = 1) :
    vonNeumann 1 ρ ∈ Set.Icc (0 : ℝ) (log (Fintype.card n)) := by
  let U := hρ.isHermitian.eigenvectorUnitary
  rw [← entropy_read_eigen hρ]
  exact ⟨entropy_nonneg (read_nonneg hρ U) (read_one U ha),
    by simpa only [one_mul] using
      shannon_le_log 1 _ zero_lt_one (read_nonneg hρ U) (read_one U ha)⟩

private theorem upper (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (ha : ρ.trace = 1) (hb : σ.trace = 1) :
    vonNeumann 1 ρ - vonNeumann 1 σ ≤ qaryEntropy (Fintype.card n) (distance hρ hσ) := by
  have ht := distance_mem hρ hσ ha hb
  by_cases hd : 2 ≤ Fintype.card n
  · rcases le_total (distance hρ hσ) (1 - 1 / (Fintype.card n : ℝ)) with h | h
    · let U := hσ.isHermitian.eigenvectorUnitary
      have hv := variation_le hρ hσ ha hb U
      calc
        _ ≤ shannon 1 (readIn U ρ) - shannon 1 (readIn U σ) := by
          rw [entropy_read_eigen hσ]
          exact sub_le_sub (vonNeumann_le_diag_basis 1 zero_lt_one hρ U) le_rfl
        _ ≤ _ := (entropy_difference (read_nonneg hρ U) (read_nonneg hσ U)
          (read_one U ha) (read_one U hb)).trans
          ((qaryEntropy_strictMonoOn hd).monotoneOn
            ⟨variation_nonneg _ _, hv.trans h⟩ ⟨ht.1, h⟩ hv)
    · obtain ⟨U, hu⟩ := attained hρ hσ ha hb
      obtain ⟨j, hj⟩ := missing_coordinate (read_one U ha) (read_one U hb)
      have hv := hu.symm.le.trans
        (variation_le_complement (read_nonneg hρ U) (read_nonneg hσ U) (read_one U ha) hj)
      calc
        _ ≤ vonNeumann 1 ρ := sub_le_self _ (entropy_range hσ hb).1
        _ ≤ shannon 1 (readIn U ρ) := vonNeumann_le_diag_basis 1 zero_lt_one hρ U
        _ ≤ _ := (one_coordinate (read_nonneg hρ U) (read_one U ha) j).trans
          ((qaryEntropy_strictAntiOn hd).antitoneOn ⟨h, ht.2⟩
            ⟨h.trans hv, sub_le_self _ (read_nonneg hρ U j)⟩ hv)
  · have hz : log (Fintype.card n) = 0 := by
      rcases (show Fintype.card n = 0 ∨ Fintype.card n = 1 by omega) with h | h <;> simp [h]
    have hr := (entropy_range hρ ha).2
    rw [hz] at hr
    exact (sub_nonpos.mpr (hr.trans (entropy_range hσ hb).1)).trans (qaryEntropy_nonneg ht.1 ht.2)

/-- **Fannes–Audenaert continuity**, at the actual trace distance,
including the decreasing part of the bound. -/
theorem fannes_audenaert (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (ha : ρ.trace = 1) (hb : σ.trace = 1) :
    |vonNeumann 1 ρ - vonNeumann 1 σ| ≤ qaryEntropy (Fintype.card n) (distance hρ hσ) := by
  refine abs_sub_le_iff.mpr ⟨upper hρ hσ ha hb, ?_⟩
  rw [distance_comm hρ hσ ha hb]
  exact upper hσ hρ hb ha

private def diagR (p : n → ℝ) : Matrix n n ℂ := diagonal fun i => (p i : ℂ)

private theorem diag_entropy {p : n → ℝ} (h : ∀ i, 0 ≤ p i) :
    vonNeumann 1 (diagR p) = shannon 1 p := by
  have hd := (vonNeumann_eq_diag_iff 1 zero_lt_one (real_diagonal_pos h)).mpr (by simp)
  simpa [diagR] using hd

private theorem diag_distance {p q : n → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (ha : (diagR p).trace = 1) (hb : (diagR q).trace = 1) :
    distance (real_diagonal_pos hp) (real_diagonal_pos hq) = variation p q := by
  apply le_antisymm
  · obtain ⟨U, hu⟩ := attained (real_diagonal_pos hp) (real_diagonal_pos hq) ha hb
    let x := fun i => max (p i - q i) 0
    let y := fun i => max (q i - p i) 0
    have he : diagR p - diagR q = diagR x - diagR y := by
      unfold diagR
      rw [diagonal_sub, diagonal_sub]
      congr 1
      funext i
      rw [← Complex.ofReal_sub, ← Complex.ofReal_sub]
      congr 1
      unfold x y
      grind
    have hv := variation_le_trace
      (real_diagonal_pos (p := x) fun _ => le_max_right _ _)
      (real_diagonal_pos (p := y) fun _ => le_max_right _ _) he U
    rw [← hu]
    simpa [diagR, trace_diagonal, Complex.re_sum, variation, x] using hv
  · have hv := variation_le (real_diagonal_pos hp) (real_diagonal_pos hq) ha hb 1
    simpa [variation, readIn] using hv

private theorem flat_tail {t d : ℝ} (hd : 0 < d) :
    d * negMulLog (t / d) = negMulLog t + t * log d := by
  by_cases h : t = 0
  · simp [h]
  rw [negMulLog, negMulLog, log_div h hd.ne']
  field_simp
  ring

/-- The bound is attained for every distance in every dimension at
least two. Use a point mass and spread the displaced mass uniformly
among all remaining coordinates. -/
theorem fannes_audenaert_sharp (hd : 2 ≤ Fintype.card n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (ρ σ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef),
      ρ.trace = 1 ∧ σ.trace = 1 ∧ distance hρ hσ = t ∧
      |vonNeumann 1 ρ - vonNeumann 1 σ| = qaryEntropy (Fintype.card n) t := by
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card n by omega)
  let d := ((Fintype.card n - 1 : ℕ) : ℝ)
  have h : 0 < d := Nat.cast_pos.mpr (by omega)
  have hx := div_nonneg ht.1 h.le
  let p := fun i => if i = j then (1 : ℝ) else 0
  let q := fun i => if i = j then 1 - t else t / d
  have hp : ∀ i, 0 ≤ p i := fun i => by unfold p; split <;> norm_num
  have hq : ∀ i, 0 ≤ q i := fun i => by unfold q; split; exact sub_nonneg.mpr ht.2; exact hx
  have split_sum (f : n → ℝ) (x : ℝ) (he : ∀ i, i ≠ j → f i = x) :
      ∑ i, f i = f j + d * x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      Finset.sum_congr rfl (g := fun _ => x) (fun i hi => he i (Finset.mem_erase.mp hi).1),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, nsmul_eq_mul]
  have ha : (diagR p).trace = 1 := by
    rw [diagR, trace_diagonal, ← Complex.ofReal_sum]
    simp [p]
  have hb : (diagR q).trace = 1 := by
    rw [diagR, trace_diagonal, ← Complex.ofReal_sum, split_sum q (t / d)
      (fun i hi => if_neg hi), mul_div_cancel₀ _ h.ne']
    simp [q]
  refine ⟨diagR p, diagR q, real_diagonal_pos hp, real_diagonal_pos hq, ha, hb,
    (diag_distance hp hq ha hb).trans ?_, ?_⟩
  · unfold variation
    rw [split_sum _ 0 (by
      intro i hi
      simp only [p, q, if_neg hi, zero_sub]
      exact max_eq_right (neg_nonpos.mpr hx))]
    simp [p, q, max_eq_left ht.1]
  · rw [diag_entropy hp, diag_entropy hq, entropy_sum, entropy_sum,
      split_sum (fun i => negMulLog (p i)) 0 (fun i hi => by simp [p, hi]),
      split_sum (fun i => negMulLog (q i)) (negMulLog (t / d)) (fun i hi => by simp [q, hi]),
      flat_tail h]
    simp only [p, q, if_true, negMulLog_one, mul_zero, add_zero, zero_sub, abs_neg]
    rw [← add_assoc, add_comm (negMulLog (1 - t)), ← qary_eq _ (by omega)]
    exact abs_of_nonneg (qaryEntropy_nonneg ht.1 ht.2)

end
end FromAxioms.EntropyContinuity
