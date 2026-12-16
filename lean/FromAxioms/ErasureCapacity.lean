import FromAxioms.ErasureLinear

/-!
# Fluctuations in the number of erasures

The product law centers each flag independently. The two-flag sum
yields the variance and hence a quantitative bound on the bad tail.
-/

namespace FromAxioms.Erasure
noncomputable section
open Matrix
variable {N Q G K : Type} [Fintype N] [DecidableEq N] [Fintype Q] [DecidableEq Q]
  [Fintype G] [Fintype K]

def fluct (p : ℝ) (b : Bool) := (if b then 1 else 0)-p

theorem covariance (p : ℝ) (i j : N) :
    mean p (fun s => fluct p (s i) * fluct p (s j)) =
      if i = j then p*(1-p) else 0 := by
  let f (a : N) (b : Bool) := bern p b *
    ((if i = a then fluct p b else 1) * (if j = a then fluct p b else 1))
  have he : mean p (fun s => fluct p (s i) * fluct p (s j)) =
      ∏ a, ∑ b, f a b := by
    rw [Fintype.prod_sum f]
    simp only [f,Finset.prod_mul_distrib,Fintype.prod_ite_eq,mean,law]
  rw [he]
  by_cases h : i = j
  · subst j
    have h₁ (a : N) : ∑ b, f a b = if i = a then p*(1-p) else 1 := by
      by_cases ha : i = a <;> simp [f,ha,bern,fluct]
      ring
    simp_rw [h₁]
    simp
  · rw [if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [f,bern,fluct,Ne.symm h]
    ring

theorem variance (p : ℝ) :
    mean p (fun s : N → Bool => ((losses s:ℝ) - Fintype.card N*p)^2) =
      Fintype.card N * (p*(1-p)) := by
  have he (s : N → Bool) :
      ((losses s:ℝ) - Fintype.card N*p) = ∑ i, fluct p (s i) := by
    simp [fluct,Finset.sum_sub_distrib,losses,Section,Fintype.card_subtype]
  have h (f : N → (N → Bool) → ℝ) :
      mean p (fun s => ∑ i, f i s) = ∑ i, mean p (f i) := by
    simp only [mean,Finset.mul_sum]
    rw [Finset.sum_comm]
  simp only [he,sq,Finset.sum_mul,Finset.mul_sum]
  rw [h (fun j s => ∑ i, fluct p (s i) * fluct p (s j))]
  have hx (j : N) : mean p (fun s => ∑ i, fluct p (s i) * fluct p (s j)) = p*(1-p) := by
    rw [h (fun i s => fluct p (s i) * fluct p (s j))]
    simp [covariance]
  simp [hx]

theorem tail_bound {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (r g : ℕ) (hg : 0 < g)
    (h : Fintype.card N * p + 2*g ≤ (r:ℝ)) :
    tail N p r g ≤ (Fintype.card N : ℝ) / g^2 := by
  have h₁ (s : N → Bool) :
      mark (r < losses s + g) * (g:ℝ)^2 ≤ ((losses s:ℝ) - Fintype.card N*p)^2 := by
    unfold mark
    split
    · rename_i hh
      have hc : (r:ℝ) < (losses s:ℝ) + g := by exact_mod_cast hh
      rw [one_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
    · rw [zero_mul]
      exact sq_nonneg _
  have he := mean_mono hp h₁
  rw [variance] at he
  simp only [mean,← mul_assoc,← Finset.sum_mul] at he
  rw [le_div_iff₀ (by positivity)]
  rw [mul_assoc _ p] at he
  exact he.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by nlinarith [sq_nonneg (p-1/2)]))

end
end FromAxioms.Erasure

/-!
# The quantum capacity of the flagged erasure channel

Use blocks of i³ channel uses. The mask contains (⌊ip⌋+3)i² symbols.
This leaves a gap of i² for each rank test after allowing a fluctuation
of i² in the number of erasures. Both costs vanish per channel use.

Bennett, DiVincenzo and Smolin, arXiv:quant-ph/9701015.
-/

namespace FromAxioms.Erasure
noncomputable section
open Matrix
variable {N Q G K : Type} [Fintype N] [DecidableEq N] [Fintype Q] [DecidableEq Q]
  [Fintype G] [Fintype K]
open Filter Topology

variable {p : ℝ}

def mask (p : ℝ) (i : ℕ) := (⌊(i:ℝ)*p⌋₊ + 3) * i^2
def redundancy (p : ℝ) (i : ℕ) := (mask p i : ℝ) / (i:ℝ)^3
def budget (d i : ℕ) := (d:ℝ) * (1/(i:ℝ) + 2/2^(i^2))

theorem slack (p : ℝ) (i : ℕ) :
    (i:ℝ)^3 * p + 2 * (i:ℝ)^2 ≤ (mask p i:ℝ) := by
  unfold mask
  push_cast
  have he := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one ((i:ℝ)*p)).le
    (sq_nonneg (i:ℝ))
  linarith

theorem mask_limit (hp : 0 ≤ p) : Tendsto (redundancy p) atTop (𝓝 p) := by
  have hu : Tendsto (fun i : ℕ => p + 3/(i:ℝ)) atTop (𝓝 p) := by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 3 |>.const_add p
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with i hi
    dsimp [redundancy]
    rw [le_div_iff₀ (by positivity)]
    linarith [slack p i,sq_nonneg (i:ℝ)]
  · filter_upwards [eventually_gt_atTop 0] with i hi
    dsimp [redundancy,mask]
    push_cast
    field_simp
    linarith [Nat.floor_le (show 0 ≤ (i:ℝ)*p by positivity)]

theorem budget_limit (d : ℕ) : Tendsto (budget d) atTop (𝓝 0) := by
  have h₁ := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
  have h₂ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0))).const_div_atTop 2
  unfold budget
  simpa [Function.comp_def] using ((h₁.add h₂).const_mul (d:ℝ))

theorem block (hp : p ∈ Set.Icc (0:ℝ) 1) (i : ℕ) (hi : 0 < i)
    (hn : 2 * mask p i ≤ i^3) (hq : 2 ≤ Fintype.card Q)
    (he : budget (Fintype.card Q) i < 1) :
    ∃ c : Code Q, c.uses = i^3 ∧ c.size = Fintype.card Q ^ (i^3-2*mask p i) ∧
      0 ≤ c.error p ∧ c.error p ≤ budget (Fintype.card Q) i := by
  have ht := tail_bound (N := Fin (i^3)) hp (mask p i) (i^2) (by positivity)
    (by simpa using slack p i)
  have h : tail (Fin (i^3)) p (mask p i) (i^2) ≤ 1/(i:ℝ) := by
    apply ht.trans_eq
    rw [Fintype.card_fin]
    push_cast
    field_simp
  have hb := mul_le_mul_of_nonneg_left (add_le_add_left h (2/(2:ℝ)^(i^2)))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card Q))
  obtain ⟨c,h₁,h₂,h₃,h₄⟩ := codes (N := Fin (i^3)) hp (i^3-2*mask p i) (mask p i) (i^2)
    (by rw [Fintype.card_fin];omega) hq (hb.trans_lt he)
  exact ⟨c,h₂.trans (Fintype.card_fin _),h₁,h₃,h₄.trans hb⟩


/-- A single sequence reaches the endpoint, including perfect transmission at p = 0. -/
theorem positive_rate (hp : p ∈ Set.Ico (0:ℝ) (1/2)) (hq : 2 ≤ Fintype.card Q) :
    Achieves Q p ((1-2*p)*Real.log (Fintype.card Q) / Real.log 2) := by
  classical
  have ht := mask_limit hp.1
  have hw := budget_limit (Fintype.card Q)
  let ok := fun i : ℕ => 0 < i ∧ 2*mask p i ≤ i^3 ∧ budget (Fintype.card Q) i < 1
  have ho : ∀ᶠ i in atTop, ok i := by
    filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually_lt_const hp.2,
      hw.eventually_lt_const zero_lt_one] with i hi hm hb
    refine ⟨hi,?_,hb⟩
    rw [redundancy,div_lt_iff₀ (by positivity)] at hm
    have hh : (2:ℝ)*(mask p i:ℝ) ≤ (i:ℝ)^3 := by linarith
    exact_mod_cast hh
  have hu : ∀ i, ok i → ∃ c : Code Q, c.uses = i^3 ∧
      c.size = Fintype.card Q ^ (i^3-2*mask p i) ∧
      0 ≤ c.error p ∧ c.error p ≤ budget (Fintype.card Q) i :=
    fun i h => block ⟨hp.1,by linarith [hp.2]⟩ i h.1 h.2.1 hq h.2.2
  have he : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  let c (i : ℕ) := if h : ok i then Classical.choose (hu i h)
    else idle Unit (Classical.choice he)
  have hc : ∀ᶠ i in atTop, (c i).uses = i^3 ∧
      (c i).size = Fintype.card Q ^ (i^3-2*mask p i) ∧
      0 ≤ (c i).error p ∧ (c i).error p ≤ budget (Fintype.card Q) i := by
    filter_upwards [ho] with i hi
    dsimp only [c]
    rw [dif_pos hi]
    exact Classical.choose_spec (hu i hi)
  refine ⟨c, (tendsto_pow_atTop (by norm_num : (3:ℕ) ≠ 0)).congr'
    (hc.mono fun _ h => h.1.symm),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw
      (hc.mono fun _ h => h.2.2.1) (hc.mono fun _ h => h.2.2.2),?_⟩
  have hr := (((tendsto_const_nhds (x := (1:ℝ))).sub (ht.const_mul 2)).mul_const
    (Real.log (Fintype.card Q))).div_const (Real.log 2)
  apply hr.congr'
  filter_upwards [ho,hc] with i hi hh
  rw [Code.rate,hh.1,hh.2.1,Nat.cast_pow,Real.log_pow,Nat.cast_sub hi.2.1]
  have hi' := hi.1
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold redundancy
  push_cast
  field_simp

/-- Capacity in qubits per use for any nonempty finite alphabet. -/
theorem quantum_capacity [Nonempty Q] (hp : p ∈ Set.Icc (0:ℝ) 1) :
    IsGreatest {r | Achieves Q p r}
      (max 0 (1-2*p) * Real.log (Fintype.card Q) / Real.log 2) := by
  refine ⟨?_,fun _ h => converse hp h⟩
  change Achieves Q p _
  by_cases h : p < 1/2
  · rw [max_eq_right (by linarith)]
    by_cases hq : 2 ≤ Fintype.card Q
    · exact positive_rate ⟨hp.1,h⟩ hq
    · have hpos : 0 < Fintype.card Q := Fintype.card_pos
      rw [show Fintype.card Q = 1 by omega,Nat.cast_one,Real.log_one,mul_zero,zero_div]
      exact zero p
  · rw [max_eq_left (by linarith),zero_mul,zero_div]
    exact zero p


end
end FromAxioms.Erasure
