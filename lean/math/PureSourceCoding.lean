import math.TypicalSubspace

/-!
# Fixed-length source coding, including the strong converse

Rates use natural logarithms. Each decoder can reproduce at most the number
of distinct messages. More generally the sum over words of the probabilities
of correct reproduction is at most that number, even with randomization.
-/

noncomputable section
namespace Theory.SourceCoding
open Filter Topology Shannon Schumacher Finset

variable {D : Type} [Fintype D] [DecidableEq D] {p : D → ℝ}
  {K : Type} [Fintype K] {n : ℕ}

/-- The decoder is allowed to reproduce any word on an atypical input. -/
def success (p : D → ℝ) (enc : Word D n → K) (dec : K → Word D n) :=
  ∑ w, prob p w * if dec (enc w) = w then 1 else 0

/-- Index the typical words themselves. Atypical words reuse one index.
Concentration guarantees a nonempty codebook at all sufficiently large lengths. -/
theorem direct (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) {r : ℝ}
    (hr : shannon 1 p < r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ (K : Type) (_ : Fintype K)
      (enc : Word D n → K) (dec : K → Word D n),
      (Fintype.card K : ℝ) ≤ Real.exp (n*r) ∧
      (∀ w ∈ typical p (r - shannon 1 p) n, dec (enc w) = w) ∧
      1 - success p enc dec < ε := by
  let δ := r - shannon 1 p
  have hd : 0 < δ := sub_pos.mpr hr
  have hm : Tendsto (fun n => ∑ w ∈ typical p δ n, prob p w) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub (concentration hp hs hd)
    rw [sub_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    exact sub_eq_of_eq_add ((normalized hs n).symm.trans
      (sum_add_sum_compl (typical p δ n) _).symm)
  filter_upwards [hm.eventually_const_lt zero_lt_one,
    hm.eventually_const_lt (show 1 - ε < 1 by linarith)] with n hn hε
  let T := typical p δ n
  obtain ⟨w₀,h₀⟩ := nonempty_of_sum_ne_zero hn.ne'
  let enc (w : Word D n) : ↥T := if h : w ∈ T then ⟨w,h⟩ else ⟨w₀,h₀⟩
  let dec (a : ↥T) := a.val
  have henc (w : Word D n) (hw : w ∈ T) : dec (enc w) = w := by simp [enc,dec,hw]
  refine ⟨↥T,inferInstance,enc,dec,?_,henc,?_⟩
  · rw [Fintype.card_coe]
    simpa only [δ,add_sub_cancel] using size_bound hp hs δ n
  have hle : ∑ w ∈ T, prob p w ≤ success p enc dec := by
    unfold success
    refine (le_of_eq (sum_congr (s₁ := T) rfl ?_)).trans
      (sum_le_univ_sum_of_nonneg fun w => mul_nonneg (prob_nonneg hp w)
        (by split <;> norm_num))
    intro w hw
    simp [henc w hw]
  exact sub_lt_comm.mp (hε.trans_le hle)

theorem packing (hp : ∀ x, 0 ≤ p x) {r : ℝ} (δ : ℝ) (s : Word D n → ℝ)
    (h₀ : ∀ w, 0 ≤ s w) (h₁ : ∀ w, s w ≤ 1)
    (hb : ∑ w, s w ≤ Real.exp (n*r)) :
    ∑ w, prob p w * s w ≤ (∑ w ∈ (typical p δ n)ᶜ, prob p w) +
      Real.exp (-(n * (shannon 1 p - r - δ))) := by
  classical
  let T := typical p δ n
  let b := Real.exp (-(n:ℝ)*(shannon 1 p - δ))
  rw [← sum_add_sum_compl T,add_comm]
  refine add_le_add (sum_le_sum fun w _ => mul_le_of_le_one_right (prob_nonneg hp w) (h₁ w)) ?_
  calc
    _ ≤ ∑ w ∈ T, b * s w := sum_le_sum fun w hw =>
      mul_le_mul_of_nonneg_right (spectral_interval hw).2 (h₀ w)
    _ = b * ∑ w ∈ T, s w := (mul_sum _ _ _).symm
    _ ≤ b * Real.exp (n*r) := mul_le_mul_of_nonneg_left
      ((sum_le_univ_sum_of_nonneg h₀).trans hb) (Real.exp_pos _).le
    _ = _ := by unfold b; rw [← Real.exp_add]; congr 1; ring

/-- Every code of the specified size has success probability tending to zero.
This includes stochastic codes with decoding kernels and shared randomness
whenever their correct probabilities satisfy the packing constraint. -/
theorem converse (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) {r : ℝ}
    (hr : r < shannon 1 p) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : Word D n → ℝ, (∀ w, 0 ≤ s w) → (∀ w, s w ≤ 1) →
      ∑ w, s w ≤ Real.exp (n*r) → ∑ w, prob p w * s w < ε := by
  let δ := (shannon 1 p - r) / 2
  have hd : 0 < δ := half_pos (sub_pos.mpr hr)
  have hg : 0 < shannon 1 p - r - δ := by unfold δ; linarith
  have hexp : Tendsto (fun n : ℕ => Real.exp (-(n * (shannon 1 p - r - δ))))
      atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hg)
  have h := (concentration hp hs hd).add hexp
  rw [zero_add] at h
  filter_upwards [h.eventually_lt_const he] with n hn
  intro s h₀ h₁ hb
  exact (packing hp δ s h₀ h₁ hb).trans_lt hn

theorem strong_converse (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) {r : ℝ}
    (hr : r < shannon 1 p) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (K : Type) (_ : Fintype K)
      (enc : Word D n → K) (dec : K → Word D n),
      (Fintype.card K : ℝ) ≤ Real.exp (n*r) → success p enc dec < ε := by
  filter_upwards [converse hp hs hr he] with n hn
  intro K _ enc dec hk
  classical
  refine hn (fun w => if dec (enc w) = w then 1 else 0)
    (fun w => by split <;> norm_num) (fun w => by split <;> norm_num) (le_trans ?_ hk)
  rw [← sum_filter, sum_const, nsmul_eq_mul,mul_one]
  norm_cast
  rw [← card_univ]
  refine card_le_card_of_injOn enc (fun w _ => mem_univ _) ?_
  intro w hw v hv h
  exact (mem_filter.mp hw).2.symm.trans ((congrArg dec h).trans (mem_filter.mp hv).2)

end Theory.SourceCoding
