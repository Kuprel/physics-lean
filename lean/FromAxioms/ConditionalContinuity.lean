import FromAxioms.EntropyMixing
import FromAxioms.StrongSubadditivity

/-!
# Continuity of conditional quantum entropy

For `C(X) = S(X) - S(Tr_A X)`, the scalar normalization terms cancel.
Apply the two mixing inequalities for `C` to the two decompositions of
a common positive matrix. Only the dimension of A enters the result.
-/

namespace FromAxioms.ConditionalContinuity

open Matrix Real Composite Shannon StrongSubadditivity Entanglement MeasureTheory
open EntropyMixing EntropyContinuity TraceDistance
open scoped ComplexOrder Kronecker
noncomputable section

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {ρ σ : Matrix (A × B) (A × B) ℂ}

/-- Entropy of A conditioned on B, in nats. -/
def conditionalEntropy (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  vonNeumann 1 ρ - vonNeumann 1 (ptraceA ρ)

omit [DecidableEq A] [DecidableEq B] [Fintype B] in
private theorem marginal_add (ρ σ : Matrix (A × B) (A × B) ℂ) :
    ptraceA (ρ + σ) = ptraceA ρ + ptraceA σ := by
  ext i j
  simp [ptraceA_apply, Finset.sum_add_distrib]

/-- The variational formula writes the negative conditional entropy as
an integral of maxima of linear functionals. -/
theorem conditional_superadditive (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    conditionalEntropy ρ + conditionalEntropy σ ≤ conditionalEntropy (ρ + σ) := by
  obtain ⟨f, hf, ef, mf⟩ := conditional_entropy_variational 1 hρ
  obtain ⟨g, hg, eg, mg⟩ := conditional_entropy_variational 1 hσ
  obtain ⟨k, hk, ek, mk⟩ := conditional_entropy_variational 1 (hρ.add hσ)
  have hle : (∫ t in (0 : ℝ)..1, k t) ≤ ∫ t in (0 : ℝ)..1, f t + g t := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hk (hf.add hg) ?_
    intro t ht
    obtain ⟨X, hx⟩ := (mk t ht).1
    have hi := add_le_add ((mf t ht).2 (Set.mem_range_self X)) ((mg t ht).2 (Set.mem_range_self X))
    apply le_of_mul_le_mul_left _ ht.1
    rw [← hx, mul_add]
    refine le_trans (le_of_eq ?_) hi
    simp only [quadraticTest, marginal_add, kronecker_add, add_mul, trace_add, Complex.add_re]
    ring
  rw [intervalIntegral.integral_add hf hg] at hle
  unfold conditionalEntropy
  linarith

/-- The excess over superadditivity is bounded by the entropy of the
flag specifying which summand was used. -/
theorem conditional_add_le (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    conditionalEntropy (ρ + σ) ≤ conditionalEntropy ρ + conditionalEntropy σ +
      negMulLog ρ.trace.re + negMulLog σ.trace.re - negMulLog (ρ.trace.re + σ.trace.re) := by
  have h := le_entropy_sum (ptraceA_posSemidef hρ) (ptraceA_posSemidef hσ)
  rw [ptraceA_trace, ptraceA_trace] at h
  unfold conditionalEntropy
  rw [marginal_add]
  linarith [entropy_sum_le hρ hσ]

theorem conditional_range (hρ : ρ.PosSemidef) (ha : ρ.trace = 1) :
    |conditionalEntropy ρ| ≤ log (Fintype.card A) := by
  have hl := (entropy_range (ptraceB_posSemidef hρ) ((ptraceB_trace ρ).trans ha)).2
  have hr := (abs_le.mp (araki_lieb 1 zero_lt_one hρ ha)).1
  have hu := vonNeumann_subadd 1 zero_lt_one hρ ha
  unfold conditionalEntropy
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem conditional_mass_bound (hρ : ρ.PosSemidef) {t : ℝ} (ht : 0 ≤ t) (ha : ρ.trace = ↑t) :
    |conditionalEntropy ρ| ≤ t * log (Fintype.card A) := by
  rcases ht.eq_or_lt with hz | ht
  · subst t
    have h := hρ.trace_eq_zero_iff.mp (by simpa using ha)
    have h0 : ptraceA ρ = 0 := by ext; simp [h, ptraceA_apply]
    rw [conditionalEntropy, h0, h]
    simp [vonNeumann]
  let X := t⁻¹ • ρ
  have hx : X.PosSemidef := hρ.smul (inv_nonneg.mpr ht.le)
  have tx : X.trace = 1 := by
    unfold X
    rw [trace_smul, ha, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ht.ne',
      Complex.ofReal_one]
  have ex : ρ = t • X := (smul_inv_smul₀ ht.ne' ρ).symm
  have eb : ptraceA (t • X) = t • ptraceA X := by
    ext i j
    simp [ptraceA_apply, Finset.smul_sum]
  have ec : conditionalEntropy ρ = t * conditionalEntropy X := by
    unfold conditionalEntropy
    rw [ex, eb, entropy_smul hx tx ht.le,
      entropy_smul (ptraceA_posSemidef hx) ((ptraceA_trace X).trans tx) ht.le]
    ring
  rw [ec, abs_mul, abs_of_pos ht]
  exact mul_le_mul_of_nonneg_left (conditional_range hx tx) ht.le

private theorem flag_entropy {t : ℝ} (ht : 0 ≤ t) :
    negMulLog t - negMulLog (1 + t) = (1 + t) * binEntropy (t / (1 + t)) := by
  let x := t / (1 + t)
  have he : (1 + t) * x = t := mul_div_cancel₀ t (by positivity : 1 + t ≠ 0)
  have hf : (1 + t) * (1 - x) = 1 := by rw [mul_sub, mul_one, he]; ring
  have ha := negMulLog_mul (1 + t) x
  have hb := negMulLog_mul (1 + t) (1 - x)
  rw [he] at ha
  rw [hf, negMulLog_one] at hb
  have h : binEntropy x = negMulLog x + negMulLog (1 - x) := by
    simp [binEntropy, negMulLog]
    ring
  rw [h]
  linarith

private theorem upper (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (ha : ρ.trace = 1) (hb : σ.trace = 1) :
    conditionalEntropy ρ - conditionalEntropy σ ≤
      2 * distance hρ hσ * log (Fintype.card A) +
      (1 + distance hρ hσ) * binEntropy (distance hρ hσ / (1 + distance hρ hσ)) := by
  obtain ⟨P, N, hp, hn, he, tp, tn⟩ := jordan hρ hσ ha hb
  have ht := (distance_mem hρ hσ ha hb).1
  have hl := conditional_superadditive hρ hn
  rw [sub_eq_sub_iff_add_eq_add.mp he, add_comm P σ] at hl
  have hu := conditional_add_le hσ hp
  rw [hb, tp, Complex.one_re, Complex.ofReal_re, negMulLog_one] at hu
  rw [← flag_entropy ht]
  linarith [(abs_le.mp (conditional_mass_bound hp ht tp)).2,
    (abs_le.mp (conditional_mass_bound hn ht tn)).1]

/-- **Winter's continuity bound for conditional entropy.** The dimension
of the conditioning system B is absent. The formula also covers equal
states, orthogonal supports and a one-dimensional system A. -/
theorem winter (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (ha : ρ.trace = 1) (hb : σ.trace = 1) :
    |conditionalEntropy ρ - conditionalEntropy σ| ≤
      2 * distance hρ hσ * log (Fintype.card A) +
      (1 + distance hρ hσ) * binEntropy (distance hρ hσ / (1 + distance hρ hσ)) := by
  refine abs_sub_le_iff.mpr ⟨upper hρ hσ ha hb, ?_⟩
  rw [distance_comm hρ hσ ha hb]
  exact upper hσ hρ hb ha

end
end FromAxioms.ConditionalContinuity
