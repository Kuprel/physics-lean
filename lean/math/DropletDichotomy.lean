import math.DropletRankPolynomials
import math.DropletThreshold

/-!
# The complete rank classification for moment fits

The seven charges are kept fixed as N varies. This shifts every
moment exponent by N−7. The polynomial certificate remains valid
after multiplication by x^(N−7) and a positive change of scale.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open MeasureTheory UnsolvedTargets.DropletProbe

theorem Law.shifted {μ : Measure ℝ} (h : Law μ) (m : ℕ) {b : ℝ} (hb : 0 < b) :
    0 ≤ test (fun i => b^i * moment μ (m+i)) := by
  let f := fun (i : Fin 8) (x : ℝ) => (coeff i*b^i.val)*x^(m+i.val)
  have k : 0 ≤ ∫ x, ∑ i, f i x ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [h.support] with x hx
    have e : (∑ i, f i x) = x^m * test (fun j => (b*x)^j) := by
      rw [← expansion,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold f
      rw [mul_pow,pow_add]
      ring
    rw [e,sos]
    positivity
  rw [integral_finsetSum _ (fun i _ => (h.finite (m+i.val)).const_mul (coeff i*b^i.val))] at k
  rw [← expansion]
  simpa only [f,integral_const_mul,mul_assoc,moment] using k

theorem seven_legal {N : ℕ} (h : 7 ≤ N) : allowed N seven := by
  intro z hz
  obtain ⟨a,b,c,d⟩ := legal.1 z hz
  exact ⟨a,b,c.trans h,d⟩

theorem seven_fails {N : ℕ} (hn : 7 ≤ N) : ¬fits N seven := by
  obtain ⟨m,rfl⟩ : ∃ m, N = m+7 := ⟨N-7,by omega⟩
  rintro ⟨μ,g,hμ,h,hg,f⟩
  have a : Law μ := ⟨hμ,fun i => (h i).1,fun i => (h i).2⟩
  let w := fun j => column (m+7) (7-j)
  let r := fun j => moment μ (m+j) / w j
  have p (j : ℕ) (hj : j ≤ 7) (ne : j ≠ 6) : 0 < w j :=
    positive (by omega) (by omega)
  have eq (i q : ℕ) (hi : i+q ≤ 7) (hz : (7-i,q) ∈ seven) : g q*r (i+q) = r i := by
    have e := normalize (i := m+i) (q := q) a.pos (seven_legal hn) f (by omega)
      (by rwa [show m+7-(m+i) = 7-i by omega])
    rw [show m+7-(m+i) = 7-i by omega,show m+7-(m+i+q) = 7-(i+q) by omega,
      add_assoc m i q] at e
    exact e
  obtain ⟨b,hb,hb'⟩ := calibrate (hg 2) (hg 3) (r := r)
    (div_pos (a.pos _) (p 4 (by decide) (by decide)))
    (eq 0 2 (by decide) (by decide)) (eq 1 2 (by decide) (by decide))
    (eq 2 2 (by decide) (by decide)) (eq 3 2 (by decide) (by decide))
    (eq 5 2 (by decide) (by decide)) (eq 0 3 (by decide) (by decide))
    (eq 1 3 (by decide) (by decide))
  let c := 7/(m+7:ℝ)
  have e (i : ℕ) (hi : i ≤ 7) (ne : i ≠ 6) :
      (c*b)^i * moment μ (m+i) = r 0*(c^i*w i) := by
    have k := hb' i hi ne
    change b^i*(moment μ (m+i)/w i) = r 0 at k
    rw [← mul_div_assoc,div_eq_iff (p i hi ne).ne'] at k
    rw [mul_pow,mul_assoc,k]
    ring
  have z : test (fun i => (c*b)^i * moment μ (m+i)) =
      r 0 * test (fun i => c^i*w i) := by
    rw [← scale_test]
    simp only [test,e 0 (by decide) (by decide),e 1 (by decide) (by decide),
      e 2 (by decide) (by decide),e 3 (by decide) (by decide),e 4 (by decide) (by decide),
      e 5 (by decide) (by decide),e 7 (by decide) (by decide)]
  have t := a.shifted m (show 0 < c*b by unfold c; positivity)
  rw [z] at t
  have g0 : 0 < r 0 := div_pos (a.pos _) (p 0 (by decide) (by decide))
  exact (mul_neg_of_pos_of_neg g0 (rank_test m)).not_ge t

theorem complete {N : ℕ} (hn : 2 ≤ N) :
    ((∀ s, allowed N s → fits N s) ↔ N ≤ 6) ∧
    ((∀ s, allowed N s → s.card ≤ 2 → fits N s) ↔ N ≤ 25) := by
  constructor
  · refine ⟨fun h => ?_,fun b _ a => small hn b a⟩
    by_contra! n
    exact seven_fails n (h seven (seven_legal n))
  refine ⟨fun h => ?_,fun b _ a l => pairs hn a (by omega) l⟩
  by_contra! n
  apply pair_fails n
  apply h _ _ Finset.card_le_two
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl <;> dsimp <;> omega

end
end Theory.Droplet.MomentFit
