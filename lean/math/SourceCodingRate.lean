import math.PureSourceCoding

/-!
# A single sequence of fixed-rate codes and a stochastic strong converse

The message set is exactly `Fin ⌊exp (n * r)⌋₊`. Neither the sequence of
encoders nor the sequence of decoders depends on an error tolerance.
For the converse both sides can randomize, including a shared finite seed.
-/

noncomputable section
namespace Theory.SourceCoding
open Filter Topology Shannon Schumacher Finset

variable {D : Type} [Fintype D] [DecidableEq D] {p : D → ℝ} {r : ℝ}

/-- Rates are in nats per symbol. -/
abbrev Messages (r : ℝ) (n : ℕ) := Fin ⌊Real.exp (n * r)⌋₊

omit [DecidableEq D] in
theorem entropy_nonneg (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    0 ≤ shannon 1 p := by
  rw [shannon, neg_mul, one_mul]
  apply neg_nonneg.mpr
  refine sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hp i) ?_
  exact Real.log_nonpos (hp i) ((single_le_sum (fun j _ => hp j) hi).trans_eq hs)

theorem fixed_length (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hr : shannon 1 p < r) (n : ℕ) :
    ∃ (enc : Word D n → Messages r n) (dec : Messages r n → Word D n),
      ∀ w ∈ typical p (r - shannon 1 p) n, dec (enc w) = w := by
  let T := typical p (r - shannon 1 p) n
  have hcard : Fintype.card ↥T ≤ Fintype.card (Messages r n) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    apply Nat.le_floor
    simpa only [T, add_sub_cancel] using size_bound hp hs (r - shannon 1 p) n
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hr' := (entropy_nonneg hp hs).trans hr.le
  have hpos : 1 ≤ ⌊Real.exp (n * r)⌋₊ :=
    (Nat.one_le_floor_iff _).mpr (Real.one_le_exp (by positivity))
  obtain ⟨a, _⟩ := nonempty_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  let fallback : Messages r n := ⟨0, hpos⟩
  let enc (w : Word D n) := if h : w ∈ T then e ⟨w, h⟩ else fallback
  let dec := Function.extend e (fun x : ↥T => x.val) (fun _ _ => a)
  refine ⟨enc, dec, fun w hw => ?_⟩
  unfold enc dec
  rw [dite_eq_left (show w ∈ T from hw), e.injective.extend_apply]

theorem rate_achievable (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hr : shannon 1 p < r) :
    ∃ (enc : ∀ n, Word D n → Messages r n) (dec : ∀ n, Messages r n → Word D n),
      (∀ n, ∀ w ∈ typical p (r - shannon 1 p) n, dec n (enc n w) = w) ∧
      Tendsto (fun n => 1 - success p (enc n) (dec n)) atTop (𝓝 0) := by
  choose enc dec h using fixed_length hp hs hr
  refine ⟨enc, dec, h, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (concentration hp hs (sub_pos.mpr hr)) ?_ ?_
  · intro n
    apply sub_nonneg.mpr
    refine (sum_le_sum ?_).trans_eq (normalized hs n)
    intro w _
    split <;> simp [prob_nonneg hp w]
  · intro n
    let T := typical p (r - shannon 1 p) n
    have low : ∑ w ∈ T, prob p w ≤ success p (enc n) (dec n) := by
      unfold success
      refine (le_of_eq (sum_congr (s₁ := T) rfl ?_)).trans
        (sum_le_univ_sum_of_nonneg fun w => mul_nonneg (prob_nonneg hp w)
          (by split <;> norm_num))
      intro w hw
      simp [h n w hw]
    rw [sub_le_iff_le_add']
    conv_lhs => rw [← normalized hs n, ← sum_add_sum_compl T]
    exact add_le_add_left low _

/-- The average on the left is the probability of correct decoding
given word w. Each decoder row has mass one across all possible words. -/
theorem stochastic_converse (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hr : r < shannon 1 p) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (K S : Type) (_ : Fintype K) (_ : Fintype S)
      (q : S → ℝ) (enc : S → Word D n → K → ℝ) (dec : S → K → Word D n → ℝ),
      (Fintype.card K : ℝ) ≤ Real.exp (n * r) →
      (∀ a, 0 ≤ q a) → ∑ a, q a = 1 →
      (∀ a w k, 0 ≤ enc a w k) → (∀ a w, ∑ k, enc a w k = 1) →
      (∀ a k w, 0 ≤ dec a k w) → (∀ a k, ∑ w, dec a k w = 1) →
      ∑ a, q a * (∑ w, prob p w * ∑ k, enc a w k * dec a k w) < ε := by
  filter_upwards [converse hp hs hr he] with n hn
  intro K S _ _ q enc dec hk hq sq henc senc hdec sdec
  have row {A : Type} [Fintype A] (f : A → ℝ) (hf : ∀ x, 0 ≤ f x)
      (sf : ∑ x, f x = 1) (x : A) : f x ≤ 1 :=
    (single_le_sum (fun i _ => hf i) (mem_univ x)).trans_eq sf
  have bound (a : S) : ∑ w, prob p w * ∑ k, enc a w k * dec a k w < ε := by
    refine hn (fun w => ∑ k, enc a w k * dec a k w)
      (fun w => sum_nonneg fun k _ => mul_nonneg (henc a w k) (hdec a k w)) ?_ ?_
    · intro w
      exact (sum_le_sum fun k _ => mul_le_of_le_one_right (henc a w k)
        (row _ (hdec a k) (sdec a k) w)).trans_eq (senc a w)
    · rw [sum_comm]
      refine le_trans (b := ∑ _k : K, (1 : ℝ)) (sum_le_sum fun k _ => ?_) (by simpa using hk)
      exact (sum_le_sum fun w _ => mul_le_of_le_one_left (hdec a k w)
        (row _ (henc a w) (senc a w) k)).trans_eq (sdec a k)
  obtain ⟨a, ha, pos⟩ := (sum_pos_iff_of_nonneg (fun i _ => hq i)).mp
    (show 0 < ∑ a, q a by rw [sq]; exact one_pos)
  calc
    _ < ∑ a, q a * ε := sum_lt_sum
      (fun i _ => mul_le_mul_of_nonneg_left (bound i).le (hq i))
      ⟨a, ha, mul_lt_mul_of_pos_left (bound a) pos⟩
    _ = ε := by rw [← sum_mul, sq, one_mul]

end Theory.SourceCoding
