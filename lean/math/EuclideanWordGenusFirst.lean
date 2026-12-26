import math.EuclideanWordGenus

/-!
# First correction on a surface of genus at least two

Among the SU(N) highest weights, only the vacuum, the fundamental and its dual
escape a uniform quadratic lower bound on Weyl's product. Removing these three
terms leaves a sum controlled by the torus partition function. The first correction
is therefore determined by two explicit terms for each positive area.
-/
namespace Theory.EuclideanWord.Strings
noncomputable section
set_option autoImplicit false

open Filter Topology Finset
open scoped Nat Real

/-- Either the outer entries differ by at least two or the inner entries are nonconstant.
With final entry zero, this excludes exactly the vacuum and the two defining weights
for N ≥ 3. -/
def LargeWeight (N : ℕ) (v : ℕ → ℤ) : Prop :=
  v (N - 1) + 2 ≤ v 0 ∨ v (N - 2) < v 1

private theorem last_factors_two (n : ℕ) :
    ∏ k ∈ range n, (1 + 2 / ((k + 1 : ℕ) : ℝ)) = ((n : ℝ) + 1) * (n + 2) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

private theorem last_ge {i j : ℕ} {v : ℕ → ℤ} {a : ℕ} (hv : v j + a ≤ v i) :
    1 + a / ((j - i : ℕ) : ℝ) ≤ weylFactor v i j := by
  have h : (a : ℝ) ≤ ((v i - v j : ℤ) : ℝ) := by
    exact_mod_cast (by omega : (a : ℤ) ≤ v i - v j)
  exact add_le_add le_rfl (div_le_div_of_nonneg_right h (Nat.cast_nonneg _))

/-- When the prefix already obeys the quadratic bound, at most two factors are
needed to propagate it. -/
private theorem last_growth {n : ℕ} {v : ℕ → ℤ} (hn : 3 ≤ n)
    (hv : ∀ i j, i ≤ j → j < n + 1 → v j ≤ v i) (hl : LargeWeight (n+1) v) :
    1 + 2 / (n : ℝ) ≤ ∏ i ∈ range n, weylFactor v i n := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1 (i : ℕ) (hi : i ∈ range n) : 1 ≤ weylFactor v i n := by
    have hle : v n + (↑(0 : ℕ) : ℤ) ≤ v i := by
      simpa using hv i n (mem_range.mp hi).le (by omega)
    simpa using last_ge hle
  have hsub (s : Finset ℕ) (hs : s ⊆ range n) :
      ∏ i ∈ s, weylFactor v i n ≤ ∏ i ∈ range n, weylFactor v i n :=
    Finset.prod_le_prod_of_subset_of_one_le₀ hs
      (fun i hi => zero_le_one.trans (h1 _ (hs hi))) (fun i hi _ => h1 i hi)
  rcases hl with h|h
  · refine le_trans ?_ (hsub {0} (singleton_subset_iff.mpr (mem_range.mpr (by omega))))
    rw [prod_singleton]
    have h2 : v n + (↑(2 : ℕ) : ℤ) ≤ v 0 := by simpa using h
    simpa using last_ge h2
  · have hl1 : v n < v 1 := lt_of_le_of_lt (hv _ _ (by omega) (by omega)) h
    have hge (i : ℕ) (hi : i ≤ 1) : 1 + 1 / (n : ℝ) ≤ weylFactor v i n := by
      have h2 : v n + (↑(1 : ℕ) : ℤ) ≤ v i := by
        have := hv i 1 hi (by omega)
        omega
      have hd : (0 : ℝ) < ↑(n - i : ℕ) := by exact_mod_cast (by omega : 0 < n - i)
      have hle : ((n - i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n i
      refine le_trans (add_le_add le_rfl
        (div_le_div_of_nonneg_left zero_le_one hd hle)) ?_
      simpa using last_ge h2
    refine le_trans ?_ (hsub {0,1} (by
      simp only [insert_subset_iff, singleton_subset_iff, mem_range]
      omega))
    rw [prod_pair (by decide : (0 : ℕ) ≠ 1)]
    have hl0 := hge 0 (by decide)
    refine le_trans ?_ (mul_le_mul hl0 (hge 1 le_rfl) (by positivity)
      (zero_le_one.trans (h1 0 (mem_range.mpr (by omega)))))
    rw [show (2 : ℝ) / n = 2 * (1 / n) by ring]
    nlinarith [sq_nonneg (1 / (n : ℝ))]

/-- Except for the three smallest SU(N) weights, Weyl's product grows at least
quadratically. The constant 1/6 is sufficient for the summable remainder. -/
theorem weylDim_quadratic {N : ℕ} {v : ℕ → ℤ} (hN : 3 ≤ N)
    (hv : ∀ i j, i ≤ j → j < N → v j ≤ v i) (hl : LargeWeight N v) :
    (N : ℝ) * (N + 1) / 6 ≤ weylDim N v := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hne : ¬ Flat 3 v := by
      intro h
      rcases hl with he|he
      · have := h 2 (by decide)
        norm_num at he
        omega
      · norm_num at he
    exact le_trans (by norm_num) (weylDim_gap hv hne)
  | succ n hn ih =>
    have hp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hpre : ∀ i j, i ≤ j → j < n → v j ≤ v i :=
      fun i j hij hj => hv i j hij (by omega)
    rw [weylDim, Finset.prod_range_succ]
    change ((n + 1 : ℕ) : ℝ) * (↑(n + 1 : ℕ) + 1) / 6 ≤
      weylDim n v * ∏ i ∈ range n, weylFactor v i n
    push_cast
    by_cases h : LargeWeight n v
    · refine le_trans ?_ (mul_le_mul (ih hpre h) (last_growth hn hv hl)
        (by positivity) (zero_le_one.trans (one_le_weylDim hpre)))
      apply le_of_eq
      field_simp
      ring
    by_cases hc : Flat n v
    · have h2 : v n + 2 ≤ v 0 := by
        rcases hl with he|he
        · simpa using he
        · rw [hc (n + 1 - 2) (by omega), hc 1 (by omega)] at he
          exact (lt_irrefl _ he).elim
      rw [weylDim_flat hc, one_mul, ← Finset.prod_range_reflect]
      have he : ((n : ℝ) + 1) * (n + 1 + 1) / 6 ≤ (n + 1) * (n + 2) / 2 := by
        nlinarith [sq_nonneg (n : ℝ)]
      refine he.trans ?_
      rw [← last_factors_two n]
      refine prod_le_prod₀ (fun _ _ => by positivity) fun k hk => ?_
      have hk' := mem_range.mp hk
      have ha : v n + (↑(2 : ℕ) : ℤ) ≤ v (n - 1 - k) := by
        rw [hc (n - 1 - k) (by omega)]
        simpa using h2
      simpa [show n - (n - 1 - k) = k + 1 by omega] using last_ge ha
    have hlt : v (n - 1) < v 0 := by
      by_contra! hf
      exact hc fun i hi => le_antisymm (hpre _ _ (Nat.zero_le _) hi)
        (hf.trans (hpre i (n - 1) (by omega) (by omega)))
    have ht : v n < v (n - 2) := by
      have h1 := hv (n - 2) (n - 1) (by omega) (by omega)
      have h2 := hv (n - 1) n (by omega) (by omega)
      simp only [LargeWeight, Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega] at h hl
      omega
    have he : ((n : ℝ) + 1) * (n + 1 + 1) / 6 ≤ n * ((n + 1) / 2) := by
      have h3 : 3 ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    refine he.trans (mul_le_mul (weylDim_gap hpre hc) ?_ (by positivity)
      (zero_le_one.trans (one_le_weylDim hpre)))
    have hprod : ∏ k ∈ range n, (if k = 0 then (1 : ℝ) else
        1 + 1 / ((k+1 : ℕ) : ℝ)) = (n + 1) / 2 := by
      have htel := weyl_telescopes n
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [Finset.prod_range_succ'] at htel ⊢
      simp only [Nat.succ_ne_zero, ite_false, ite_true, mul_one]
      norm_num at htel ⊢
      linarith
    rw [← hprod, ← Finset.prod_range_reflect (fun i => weylFactor v i n)]
    refine prod_le_prod₀ (fun i _ => by split <;> positivity) fun k hk => ?_
    have hk' := mem_range.mp hk
    split
    · have ha : v n + (↑(0 : ℕ) : ℤ) ≤ v (n - 1 - k) := by
        simpa using hv (n - 1 - k) n (by omega) (by omega)
      simpa using last_ge ha
    · have ha : v n + (↑(1 : ℕ) : ℤ) ≤ v (n - 1 - k) := by
        have := hv (n - 1 - k) (n - 2) (by omega) (by omega)
        omega
      simpa [show n - (n - 1 - k) = k + 1 by omega] using last_ge ha

/-! ## The three exceptional weights -/

variable {N : ℕ}

/-- The vacuum. -/
def singlet (N : ℕ) : SUWeight N :=
  ⟨detWeight N 0, by simp [detWeight, entry]⟩

/-- The defining representation in the chosen SU(N) representatives. -/
def defining (hN : 3 ≤ N) : SUWeight N :=
  ⟨fundamental N, by rw [entry_fundamental (by omega), ite_eq_right (by omega)]⟩

/-- The dual of the defining representation, shifted to have final entry zero. -/
def dualDefining (N : ℕ) : SUWeight N where
  val := ⟨fun i => if i.val + 1 < N then 1 else 0, by
    intro i j hij
    have := Fin.le_def.mp hij
    dsimp only
    split_ifs <;> omega⟩
  property := by
    simp only [entry]
    split_ifs <;> omega

theorem entry_dual {i : ℕ} (hi : i < N) :
    entry (dualDefining N).val.val i = if i + 1 < N then 1 else 0 := by
  simp [dualDefining, entry, hi]

theorem dimension_dual (hN : 3 ≤ N) : dimension (dualDefining N).val = N := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  let v := entry (dualDefining (n+1)).val.val
  have ho (i : ℕ) (hi : i < n) : v i = 1 := by
    dsimp only [v]
    rw [entry_dual (by omega), ite_eq_left (by omega)]
  have hz : v n = 0 := (dualDefining (n+1)).property
  have hf : Flat n v := fun i hi => (ho i hi).trans (ho 0 (by omega)).symm
  change weylDim (n+1) v = _
  rw [weylDim, prod_range_succ]
  change weylDim n v * (∏ i ∈ range n, weylFactor v i n) = _
  rw [weylDim_flat hf, one_mul, ← weyl_telescopes n, ← prod_range_reflect (fun i => weylFactor v i n)]
  refine Finset.prod_congr rfl fun k hk => ?_
  have := mem_range.mp hk
  simp [weylFactor, ho _ (by omega : n - 1 - k < n), hz, show n - (n - 1 - k) = k + 1 by omega]

theorem casimirSU_dual (hN : 3 ≤ N) :
    casimirSU N (dualDefining N).val.val = (N : ℝ) - 1 / N := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  let v := entry (dualDefining (n+1)).val.val
  have ho (i : ℕ) (hi : i < n) : v i = 1 := by
    dsimp only [v]
    rw [entry_dual (by omega), ite_eq_left (by omega)]
  have hz : v n = 0 := (dualDefining (n+1)).property
  have hsum : ∑ i ∈ range (n+1), v i = (n : ℤ) := by
    rw [sum_range_succ, hz, add_zero, sum_congr rfl (fun i hi => ho i (mem_range.mp hi))]
    simp
  have hc : casimirN (n+1) v = 2 * n := by
    rw [casimirN, sum_range_succ, hz, zero_mul, add_zero]
    have h (i : ℕ) (hi : i ∈ range n) :
        v i * (v i + ((n+1 : ℕ) : ℤ) - 1 - 2 * i) = (n : ℤ) + 1 - 2 * i := by
      rw [ho i (mem_range.mp hi)]
      push_cast
      ring
    rw [sum_congr rfl h, sum_lin]
    ring
  rw [casimirSU_entry]
  change casimirSUseq (n+1) v = _
  rw [casimirSUseq, hsum, hc]
  push_cast
  field_simp
  ring

private theorem defining_distinct (hN : 3 ≤ N) :
    singlet N ≠ defining hN ∧ singlet N ≠ dualDefining N ∧ defining hN ≠ dualDefining N := by
  have ha : (singlet N).val.val ⟨0, by omega⟩ = 0 := rfl
  have hb : (defining hN).val.val ⟨0, by omega⟩ = 1 := rfl
  have hc : (dualDefining N).val.val ⟨0, by omega⟩ = 1 := ite_eq_left (by dsimp; omega)
  have hd : (defining hN).val.val ⟨1, by omega⟩ = 0 := rfl
  have he : (dualDefining N).val.val ⟨1, by omega⟩ = 1 := ite_eq_left (by dsimp; omega)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h, hb] at ha
    contradiction
  · rw [h, hc] at ha
    contradiction
  · rw [h, he] at hd
    contradiction

/-- Every SU(N) representative outside the vacuum and the defining pair satisfies
the quadratic dimension bound. -/
theorem dimension_other (hN : 3 ≤ N) (w : SUWeight N)
    (hs : w ≠ singlet N) (hf : w ≠ defining hN) (hd : w ≠ dualDefining N) :
    (N : ℝ) * (N + 1) / 6 ≤ dimension w.val := by
  let v := entry w.val.val
  have h (i j : ℕ) (hij : i ≤ j) (hj : j < N) : v j ≤ v i := entry_anti w.val hij hj
  refine weylDim_quadratic hN h ?_
  by_contra hsmall
  have hz : v (N - 1) = 0 := w.property
  have he (i : Fin N) : v i.val = w.val.val i := by simp [v, entry]
  have h0 (i : ℕ) (hi : i < N) : 0 ≤ v i := hz ▸ h i (N-1) (by omega) (by omega)
  have hm := h0 1 (by omega)
  have ht := h 0 1 (by omega) (by omega)
  change ¬ LargeWeight N v at hsmall
  unfold LargeWeight at hsmall
  by_cases hzero : v 0 = 0
  · apply hs
    refine Subtype.ext (Subtype.ext (funext fun i => ?_))
    change w.val.val i = 0
    rw [← he i]
    exact le_antisymm ((h 0 _ (Nat.zero_le _) i.isLt).trans_eq hzero) (h0 _ i.isLt)
  by_cases hfirst : v 1 = 0
  · apply hf
    refine Subtype.ext (Subtype.ext (funext fun i => ?_))
    change w.val.val i = if i.val = 0 then 1 else 0
    rw [← he i]
    split
    · next hi => rw [hi]; omega
    · have := h 1 i.val (by omega) i.isLt
      have := h0 _ i.isLt
      omega
  · apply hd
    refine Subtype.ext (Subtype.ext (funext fun i => ?_))
    change w.val.val i = if i.val + 1 < N then 1 else 0
    rw [← he i]
    split
    · have := h i.val (N-2) (by omega) (by omega)
      have := h 0 i.val (Nat.zero_le _) i.isLt
      omega
    · rw [show i.val = N - 1 by omega, hz]

/-! ## The scaled remainder -/

/-- The common exponential factor for the defining pair at finite rank. -/
def definingTerm (N : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(t / 2) * (1 - 1 / (N : ℝ) ^ 2))

private def boltzmann (t : ℝ) (w : SUWeight N) : ℝ :=
  Real.exp (-(t / (2 * N) * casimirSU N w.val.val))

private def scaled (h : ℕ) (t : ℝ) (w : SUWeight N) : ℝ :=
  (N : ℝ) ^ (2*h) * (boltzmann t w / dimension w.val ^ (2*h))

private theorem scaled_vacuum (hN : 3 ≤ N) (h : ℕ) (t : ℝ) :
    scaled h t (singlet N) = (N : ℝ) ^ (2*h) := by
  have hd : dimension (singlet N).val = 1 := weylDim_flat (flat_det (by omega) 0)
  have hc : casimirSU N (singlet N).val.val = 0 := by
    change casimirSU N (detWeight N 0).val = 0
    rw [casimirSU, casimir_det]
    simp [detWeight]
  simp [scaled, boltzmann, hd, hc]

private theorem scaled_pair (hN : 3 ≤ N) (h : ℕ) (t : ℝ) (w : SUWeight N)
    (hd : dimension w.val = N) (hc : casimirSU N w.val.val = (N : ℝ) - 1 / N) :
    scaled h t w = definingTerm N t := by
  have hp : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [scaled, hd, mul_div_cancel₀ _ (pow_ne_zero _ hp), boltzmann, hc, definingTerm]
  congr 1
  field_simp

private theorem scaled_other (hN : 3 ≤ N) (h : ℕ) (t : ℝ) (w : SUWeight N)
    (hs : w ≠ singlet N) (hf : w ≠ defining hN) (hd : w ≠ dualDefining N) :
    scaled h t w ≤ (6 / ((N : ℝ) + 1)) ^ (2*h) * boltzmann t w := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hw := dimension_other hN w hs hf hd
  have h1 : 0 < dimension w.val := zero_lt_one.trans_le (dimension_ge_one _)
  have hq : (N : ℝ) / dimension w.val ≤ 6 / ((N : ℝ) + 1) := by
    rw [div_le_div_iff₀ h1 (by positivity)]
    linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg hp.le h1.le) hq (2*h)) (show 0 ≤ boltzmann t w from
      (Real.exp_pos _).le))
  rw [scaled, div_pow]
  ring

/-- An explicit error bound after removing the vacuum and the two defining weights.
The right side tends to zero at every fixed positive h and t. -/
theorem surfaceZSU_remainder (hN : 3 ≤ N) (h : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ (N : ℝ) ^ (2*h) * (surfaceZSU N h t - 1) - 2 * definingTerm N t ∧
    (N : ℝ) ^ (2*h) * (surfaceZSU N h t - 1) - 2 * definingTerm N t ≤
      (6 / ((N : ℝ) + 1)) ^ (2*h) * torusZSU N t := by
  classical
  let s : Finset (SUWeight N) := {singlet N, defining hN, dualDefining N}
  let F : SUWeight N → ℝ := scaled h t
  let P := (s : Set (SUWeight N)).indicator F
  let c := (6 / ((N : ℝ) + 1)) ^ (2*h)
  have h1 : 1 ≤ N := by omega
  have hb : Summable (boltzmann (N := N) t) := torusZSU_summable h1 ht
  have hg := handle_summable (fun w : SUWeight N => w.val) _ h (fun _ => (Real.exp_pos _).le) hb
  have hF : Summable F := hg.mul_left _
  have hP : Summable P := hF.indicator _
  have htotal : ∑' w, F w = (N : ℝ) ^ (2*h) * surfaceZSU N h t :=
    hg.tsum_mul_left _
  have he : ∑' w, P w = (N : ℝ) ^ (2*h) + 2 * definingTerm N t := by
    have heq : ∑' w, P w = ∑ w ∈ s, F w := by
      rw [tsum_eq_sum (s := s) (fun w hw => Set.indicator_of_notMem hw F)]
      exact Finset.sum_congr rfl fun w hw => Set.indicator_of_mem hw F
    obtain ⟨ha,hb',hc⟩ := defining_distinct hN
    have hmem : singlet N ∉ ({defining hN, dualDefining N} : Finset _) := by simp [ha,hb']
    rw [heq]
    change ∑ w ∈ insert (singlet N) {defining hN,dualDefining N}, scaled h t w = _
    rw [sum_insert hmem, sum_pair hc, scaled_vacuum hN,
      scaled_pair hN h t (defining hN) (dimension_fundamental h1) (casimirSU_fundamental h1),
      scaled_pair hN h t (dualDefining N) (dimension_dual hN) (casimirSU_dual hN),
      two_mul (definingTerm N t)]
  have hi (w : SUWeight N) : 0 ≤ F w - P w ∧ F w - P w ≤ c * boltzmann t w := by
    by_cases hm : w ∈ s
    · rw [show P w = F w from Set.indicator_of_mem hm F, sub_self]
      exact ⟨le_rfl,mul_nonneg (by unfold c; positivity) (Real.exp_pos _).le⟩
    · rw [show P w = 0 from Set.indicator_of_notMem hm F, sub_zero]
      simp only [s, mem_insert, mem_singleton, not_or] at hm
      have hw : 0 < dimension w.val := zero_lt_one.trans_le (dimension_ge_one _)
      exact ⟨mul_nonneg (by positivity) (div_nonneg (Real.exp_pos _).le (pow_pos hw _).le),
        scaled_other hN h t w hm.1 hm.2.1 hm.2.2⟩
  have hrest : ∑' w, (F w - P w) =
      (N : ℝ) ^ (2*h) * (surfaceZSU N h t - 1) - 2 * definingTerm N t := by
    rw [hF.tsum_sub hP, htotal, he]
    ring
  rw [← hrest]
  refine ⟨tsum_nonneg fun w => (hi w).1, ?_⟩
  exact ((hF.sub hP).tsum_le_tsum (fun w => (hi w).2) (hb.mul_left c)).trans_eq
    (hb.tsum_mul_left c)

/-- At every fixed genus g = 1+h ≥ 2 and t > 0, the first correction is
2 exp(−t/2) N^(2−2g), one contribution from each member of the defining pair. -/
theorem surfaceZSU_first {h : ℕ} (hh : 0 < h) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (2*h) * (surfaceZSU N h t - 1)) atTop
      (𝓝 (2 * Real.exp (-(t / 2)))) := by
  have hn : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hstep : Tendsto (fun N : ℕ => 6 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun N => le_add_of_nonneg_right
      (by norm_num : (0 : ℝ) ≤ 1)) hn)
  have hu := (hstep.pow (2*h)).mul (torusZSU_tendsto ht)
  rw [zero_pow (by omega : 2*h ≠ 0), zero_mul] at hu
  have hr : Tendsto (fun N : ℕ => (N : ℝ) ^ (2*h) * (surfaceZSU N h t - 1) -
      2 * definingTerm N t) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (eventually_atTop.mpr ⟨3, fun _ hN => (surfaceZSU_remainder hN h ht).1⟩)
      (eventually_atTop.mpr ⟨3, fun _ hN => (surfaceZSU_remainder hN h ht).2⟩)
  have hz : Tendsto (fun N : ℕ => 1 / (N : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hn)
  have he := (((hz.const_sub 1).const_mul (-(t/2))).rexp).const_mul 2
  rw [sub_zero, mul_one] at he
  have hsum := hr.add he
  rw [zero_add] at hsum
  simpa only [definingTerm, sub_add_cancel] using hsum

/-- Taking the logarithm preserves this first correction, so the connected free
energy has the same coefficient in the convention of row 7o. -/
theorem surfaceZSU_log_first {h : ℕ} (hh : 0 < h) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (2*h) * Real.log (surfaceZSU N h t)) atTop
      (𝓝 (2 * Real.exp (-(t / 2)))) := by
  have hi := surfaceZSU_first hh ht
  have lo := hi.div (surfaceZSU_tendsto hh ht) one_ne_zero
  rw [div_one] at lo
  have hp (N : ℕ) (hN : 1 ≤ N) : 0 < surfaceZSU N h t :=
    zero_lt_one.trans_le (sub_nonneg.mp (surfaceZSU_bounds hN h ht).1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    (eventually_atTop.mpr ⟨1, fun N hN => ?_⟩) (eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
  · rw [Pi.div_apply, mul_div_assoc, sub_div, div_self (hp N hN).ne', one_div]
    exact mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (hp N hN)) (by positivity)
  · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hp N hN)) (by positivity)

end
end Theory.EuclideanWord.Strings
