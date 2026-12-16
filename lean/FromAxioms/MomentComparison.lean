import FromAxioms.StableTilt

/-!
# A moment comparison for sums of squares

The normalized form of Young's inequality lets the coefficient of each
square be chosen from its own moment bound, including degenerate terms.
-/
namespace FromAxioms.MomentComparison
open StableTilt MeasureTheory Finset
noncomputable section

theorem young {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (p : ℕ) :
    (p+1:ℝ) * (x^p*y) ≤ p * x^(p+1) + y^(p+1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    push_cast
    have h := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ p+1 by positivity)
      (pow_nonneg hx p)) (sq_nonneg (x-y))
    simp only [pow_succ] at ih ⊢
    linarith only [h,mul_le_mul_of_nonneg_right ih hy]

variable {E : Type} [TopologicalSpace E] [MeasurableSpace E] {μ : Measure E}
  [IsProbabilityMeasure μ] {X Y : E → ℝ}

theorem zero {p : ℕ} (hy : ∀ x, 0 ≤ Y x) (oy : Observable μ Y)
    (le : (∫ x, Y x^(p+1) ∂μ) ≤ 0) : Y =ᵐ[μ] 0 := by
  have h : (0 : E → ℝ) ≤ fun x => Y x^(p+1) := fun x => pow_nonneg (hy x) _
  have a := (integral_eq_zero_iff_of_nonneg h (oy.pow _).int).mp
    (le.antisymm (integral_nonneg h))
  filter_upwards [a] with x hx
  exact (pow_eq_zero_iff (Nat.succ_ne_zero p)).mp hx

theorem mixed {b c : ℝ} {p : ℕ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ox : Observable μ X) (hx : ∀ x, 0 ≤ X x)
    (oy : Observable μ Y) (hy : ∀ x, 0 ≤ Y x)
    (le : (∫ x, Y x^(p+1) ∂μ) ≤ c^(p+1)) :
    b * ((p+1:ℝ) * ∫ x, X x^p * Y x ∂μ) ≤
      c * (p * (∫ x, X x^(p+1) ∂μ) + b^(p+1)) := by
  rcases hc.eq_or_lt with rfl|hc
  · simp only [zero_pow (Nat.succ_ne_zero p)] at le
    have a := zero hy oy le
    have h : (∫ x, X x^p * Y x ∂μ) = 0 := by
      rw [← integral_zero E ℝ (μ := μ)]
      apply integral_congr_ae
      filter_upwards [a] with x hx'
      simp [show Y x = 0 from hx']
    simp [h]
  let r := b/c
  have hr : 0 ≤ r := div_nonneg hb hc.le
  have er : c*r = b := mul_div_cancel₀ b hc.ne'
  have f (x) := young (hx x) (mul_nonneg hr (hy x)) p
  simp only [mul_pow,show ∀ x, (p+1:ℝ) * (X x^p * (r * Y x)) =
    r * ((p+1:ℝ) * (X x^p * Y x)) from fun x => by ring] at f
  have u := integral_mono
    ((((ox.pow p).mul oy).int.const_mul ((p:ℝ)+1)).const_mul r)
    ((((ox.pow (p+1)).int.const_mul p)).add ((oy.pow (p+1)).int.const_mul (r^(p+1)))) f
  simp only [Pi.add_apply,integral_add ((ox.pow (p+1)).int.const_mul (p:ℝ))
    ((oy.pow (p+1)).int.const_mul _),integral_const_mul] at u
  have v := u.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left le (pow_nonneg hr _)))
  rw [← mul_pow,mul_comm r c,er] at v
  simpa only [← mul_assoc c,er] using mul_le_mul_of_nonneg_left v hc.le


/-- Sum the comparisons with coefficients fixed by the second moments. -/
theorem combine {ι : Type} [Fintype ι] {p : ℕ} {a b : ℝ} {c : ι → ℝ}
    {Z : ι → E → ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : ∀ i, 0 ≤ c i)
    (ox : Observable μ X) (hx : ∀ x, 0 ≤ X x)
    (oz : ∀ i, Observable μ (Z i)) (hz : ∀ i x, 0 ≤ Z i x)
    (le : ∀ i, (∫ x, Z i x^(p+1) ∂μ) ≤ c i^(p+1))
    (expand : (∫ x, X x^(p+1) ∂μ) = a * ∑ i, ∫ x, X x^p * Z i x ∂μ)
    (total : a * ∑ i, c i = b) : (∫ x, X x^(p+1) ∂μ) ≤ b^(p+1) := by
  have t := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ)
    (fun i _ => mixed hb.le (hc i) ox hx (oz i) (hz i) (le i))) ha
  rw [← sum_mul,← mul_sum,← mul_sum,mul_left_comm a,mul_left_comm a,
    ← expand,← mul_assoc a,total] at t
  apply le_of_mul_le_mul_left _ hb
  linarith only [t]


end
end FromAxioms.MomentComparison
