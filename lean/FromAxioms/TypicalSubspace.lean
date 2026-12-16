import FromAxioms.ChoiRank
import FromAxioms.Shannon

/-!
# The spectral typical set of an independent quantum source

Rates are natural logarithms of dimensions per copy. Zero eigenvalues
receive no probability. The proof needs no full-rank hypothesis.
-/

namespace FromAxioms.Schumacher
noncomputable section
open Matrix Shannon QuantumChannels QuantumCode Filter Topology
variable {D K I J : Type} [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K]
  [Fintype I] [Fintype J]

abbrev Word (D : Type) (n : ℕ) := Fin n → D

def prob (p : D → ℝ) {n : ℕ} (w : Word D n) := ∏ i, p (w i)

def centered (p : D → ℝ) (x : D) := -Real.log (p x) - shannon 1 p

def spread (p : D → ℝ) := ∑ x, p x * (centered p x)^2

def offset (p : D → ℝ) {n : ℕ} (w : Word D n) := ∑ i, centered p (w i)

def typical (p : D → ℝ) (δ : ℝ) (n : ℕ) : Finset (Word D n) :=
  Finset.univ.filter fun w => 0 < prob p w ∧ |offset p w| ≤ n * δ

omit [Fintype D] [DecidableEq D] in
theorem prob_nonneg {p : D → ℝ} (hp : ∀ x, 0 ≤ p x) {n : ℕ} (w : Word D n) :
    0 ≤ prob p w := Finset.prod_nonneg fun _ _ => hp _

omit [DecidableEq D] in
theorem normalized {p : D → ℝ} (hs : ∑ x, p x = 1) (n : ℕ) :
    ∑ w : Word D n, prob p w = 1 := by
  simpa only [hs, Finset.prod_const_one,prob] using
    (Fintype.prod_sum (fun _ : Fin n => p)).symm

omit [DecidableEq D] in
theorem mean_zero {p : D → ℝ} (hs : ∑ x, p x = 1) :
    ∑ x, p x * centered p x = 0 := by
  simp only [centered,mul_sub,mul_neg,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
    ← Finset.sum_mul,hs,shannon]
  ring

omit [DecidableEq D] in
theorem covariance {p : D → ℝ} (hs : ∑ x, p x = 1) {n : ℕ} (i j : Fin n) :
    ∑ w : Word D n, prob p w * (centered p (w i) * centered p (w j)) =
      if i = j then spread p else 0 := by
  let f (a : Fin n) (x : D) := p x *
    ((if i = a then centered p x else 1) * (if j = a then centered p x else 1))
  have he : ∑ w : Word D n, prob p w * (centered p (w i) * centered p (w j)) =
      ∏ a, ∑ x, f a x := by
    rw [Fintype.prod_sum f]
    simp only [f,Finset.prod_mul_distrib,Fintype.prod_ite_eq,prob]
  rw [he]
  by_cases h : i = j
  · subst j
    have h₁ (a : Fin n) : ∑ x, f a x = if i = a then spread p else 1 := by
      by_cases ha : i = a <;> simp [f,ha,spread,sq,hs]
    simp_rw [h₁]
    simp
  · rw [if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [f,Ne.symm h,mean_zero hs]

omit [DecidableEq D] in
theorem block_variance {p : D → ℝ} (hs : ∑ x, p x = 1) (n : ℕ) :
    ∑ w : Word D n, prob p w * (offset p w)^2 = n * spread p := by
  have h (f : Fin n → Word D n → ℝ) :
      ∑ w, prob p w * ∑ i, f i w = ∑ i, ∑ w, prob p w * f i w := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  have ho (w : Word D n) : (offset p w)^2 = ∑ j, ∑ i, centered p (w i) * centered p (w j) := by
    simp only [offset,sq,Finset.sum_mul,Finset.mul_sum]
  simp_rw [ho]
  rw [h (fun j w => ∑ i, centered p (w i) * centered p (w j))]
  have hx (j : Fin n) : ∑ w : Word D n, prob p w *
      ∑ i, centered p (w i) * centered p (w j) = spread p := by
    rw [h (fun i w => centered p (w i) * centered p (w j))]
    simp [covariance hs]
  simp [hx]

theorem tail {p : D → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    {δ : ℝ} (hd : 0 < δ) {n : ℕ} (hn : 0 < n) :
    ∑ w ∈ (typical p δ n)ᶜ, prob p w ≤ (spread p / δ^2) / n := by
  have h : (∑ w ∈ (typical p δ n)ᶜ, prob p w) * ((n:ℝ)*δ)^2 ≤ n * spread p := by
    rw [Finset.sum_mul,← block_variance hs]
    refine le_trans (b := ∑ w ∈ (typical p δ n)ᶜ, prob p w * (offset p w)^2)
      (Finset.sum_le_sum ?_) (Finset.sum_le_univ_sum_of_nonneg fun w =>
        mul_nonneg (prob_nonneg hp w) (sq_nonneg _))
    intro w hw
    rcases (prob_nonneg hp w).eq_or_lt with he | he
    · rw [← he, zero_mul, zero_mul]
    have hw' : n*δ < |offset p w| := by simpa [typical,he] using hw
    exact mul_le_mul_of_nonneg_left (by
      simpa using pow_le_pow_left₀ (by positivity) hw'.le 2) he.le
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn',le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hn'
  convert h using 1 <;> first | rfl | ring

theorem concentration {p : D → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun n => ∑ w ∈ (typical p δ n)ᶜ, prob p w) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  · exact Eventually.of_forall fun n => Finset.sum_nonneg fun w _ => prob_nonneg hp w
  · exact (eventually_gt_atTop 0).mono fun n hn => tail hp hs hd hn

omit [DecidableEq D] in
theorem spectral_interval {p : D → ℝ} {δ : ℝ} {n : ℕ} {w : Word D n}
    (hw : w ∈ typical p δ n) :
    Real.exp (-(n:ℝ)*(shannon 1 p + δ)) ≤ prob p w ∧
    prob p w ≤ Real.exp (-(n:ℝ)*(shannon 1 p - δ)) := by
  obtain ⟨hw₁,hw₂⟩ := (Finset.mem_filter.mp hw).2
  have hl : offset p w = -Real.log (prob p w) - n * shannon 1 p := by
    rw [prob,Real.log_prod (Finset.prod_ne_zero_iff.mp hw₁.ne')]
    simp [offset,centered,Finset.sum_sub_distrib]
  rw [hl,abs_le] at hw₂
  rw [← Real.le_log_iff_exp_le hw₁,← Real.log_le_iff_le_exp hw₁]
  constructor <;> linarith

omit [DecidableEq D] in
theorem size_bound {p : D → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (δ : ℝ) (n : ℕ) :
    ((typical p δ n).card : ℝ) ≤ Real.exp (n*(shannon 1 p + δ)) := by
  have h := (Finset.sum_le_sum (s := typical p δ n)
    (fun _ hw => (spectral_interval hw).1)).trans
      ((Finset.sum_le_univ_sum_of_nonneg (prob_nonneg hp)).trans_eq (normalized hs n))
  rw [Finset.sum_const,nsmul_eq_mul,neg_mul,Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),one_mul] at h
  exact h


end
end FromAxioms.Schumacher
