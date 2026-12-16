import FromAxioms.SingletBlocks

/-!
# Reversible entanglement rates for independent pure pairs

Work in local Schmidt bases. The single-copy weights are any finite
probability distribution, possibly with zeros. On n copies the labels are
words and their weights multiply. On k singlets the labels are k-bit
strings with equal weights (after a fixed local basis change).

Below the reduced entropy in bits, concentration succeeds and dilution
has fidelity tending to zero. Above it the roles are exchanged. The bounds
are uniform over the integer number of singlets on the indicated side.
-/
namespace FromAxioms.SingletRates
open Filter Real Matrix Shannon SchmidtConversion SingletBlocks Schumacher
open scoped Topology ComplexOrder
noncomputable section

abbrev Bits (k : ℕ) := Fin k → Bool

theorem dimension (k : ℕ) : (Fintype.card (Bits k) : ℝ) = exp (k * log 2) := by
  simp [Bits,exp_nat_mul,exp_log (show (0:ℝ) < 2 by norm_num)]

theorem log_two : 0 < log 2 := log_pos (by norm_num)

variable {D : Type} [Fintype D] [DecidableEq D] {p : D → ℝ} {r ε : ℝ}

def bits (p : D → ℝ) := shannon 1 p / log 2

/-- The coefficient of a Schmidt pair is the square root of its weight. -/
theorem reduced (hp : ∀ i, 0 ≤ p i) :
    let ψ := fun x : D × D => ket p x.1 x.2
    bits p = vonNeumann 1 (Composite.ptraceB (Universal.ketbra ψ ψ)) / log 2 := by
  intro ψ
  have eq : Composite.ptraceB (Universal.ketbra ψ ψ) = diagonal (fun i => (p i : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [Composite.ptraceB_apply,Universal.ketbra_apply,ψ,ket,diagonal_apply,
        ← sq,← Complex.ofReal_pow,sq_sqrt (hp _)]
    simp [Composite.ptraceB_apply,Universal.ketbra_apply,ψ,ket,diagonal_apply,h,Ne.symm h]
  have pos : (diagonal (fun i => (p i : ℂ))).PosSemidef :=
    PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr ⟨hp i,rfl⟩
  rw [eq,(vonNeumann_eq_diag_iff 1 one_pos pos).mpr (by simp)]
  simp [bits]

omit [DecidableEq D] in
private theorem gap {x : ℝ} (h : 0 < x) :
    Tendsto (fun n : ℕ => exp (-(n*x))) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const h)

variable (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
include hp hs

private theorem kept {δ : ℝ} (h : 0 < δ) :
    Tendsto (fun n => ∑ x ∈ typical p δ n, prob p x) atTop (𝓝 1) := by
  have hm := (tendsto_const_nhds (x := (1:ℝ))).sub (Schumacher.concentration hp hs h)
  rw [sub_zero] at hm
  exact hm.congr' (Eventually.of_forall fun n =>
    sub_eq_of_eq_add ((normalized hs n).symm.trans
      (Finset.sum_add_sum_compl (typical p δ n) _).symm))

/-- Every smaller rate can be distilled by one local measurement
and a classical message. -/
theorem concentration (hr : r < bits p) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≤ (n:ℝ)*r →
      ∃ f, 1-ε < f ∧ Direct (input (Bits k) (prob p (n := n))) (pairs (Bits k) (Word D n)) f := by
  have h := (lt_div_iff₀ log_two).mp hr
  let δ := (shannon 1 p - r * log 2)/2
  have hd : 0 < δ := by unfold δ; linarith
  have hδ : 0 < shannon 1 p - δ - r*log 2 := by unfold δ; linarith
  have pos : Nonempty D := (Finset.nonempty_of_sum_ne_zero
    (hs.trans_ne one_ne_zero)).to_subtype.map Subtype.val
  have hm := kept hp hs hd
  filter_upwards [hm.eventually_const_lt (show 1-ε < 1 by linarith),
    hm.eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num),
    (gap hδ).eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with n hn hm' hg
  intro k hk
  refine ⟨_,hn,concentrate _ (prob_nonneg hp) _ (by linarith) ?_⟩
  intro i hi
  rw [dimension]
  refine (mul_le_mul_of_nonneg_left (spectral_interval hi).2 (exp_pos _).le).trans
    (le_trans ?_ (hg.le.trans hm'.le))
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hk log_two.le]

/-- Every larger rate suffices to create the copies. -/
theorem dilution (hr : bits p < r) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (n:ℝ)*r ≤ k →
      ∃ f, 1-ε < f ∧ Direct (pairs (Bits k) (Word D n)) (input (Bits k) (prob p (n := n))) f := by
  have h := (div_lt_iff₀ log_two).mp hr
  let δ := r * log 2 - shannon 1 p
  have hd : 0 < δ := sub_pos.mpr h
  have pos : Nonempty D := (Finset.nonempty_of_sum_ne_zero
    (hs.trans_ne one_ne_zero)).to_subtype.map Subtype.val
  filter_upwards [((kept hp hs hd).pow 2).eventually_const_lt
    (show 1-ε < 1^2 by linarith)] with n hn
  intro k hk
  refine ⟨_,hn,dilute _ (prob_nonneg hp) (normalized hs n) _ ?_⟩
  rw [dimension]
  refine (size_bound hp hs δ n).trans (exp_le_exp.mpr ?_)
  unfold δ
  linarith only [mul_le_mul_of_nonneg_right hk log_two.le]

/-- Above the entropy, even probabilistic product Kraus operations
have vanishing total fidelity for concentration. -/
theorem concentration_converse (hr : bits p < r) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (n:ℝ)*r ≤ k →
      ∀ f, Possible (input (Bits k) (prob p (n := n))) (pairs (Bits k) (Word D n)) f → f < ε := by
  have h := (div_lt_iff₀ log_two).mp hr
  let δ := (r*log 2 - shannon 1 p)/2
  have hd : 0 < δ := by unfold δ; linarith
  have hδ : 0 < r*log 2 - shannon 1 p - δ := by unfold δ; linarith
  have lim := ((gap hδ).add (Schumacher.concentration hp hs hd)).const_mul 2
  rw [zero_add,mul_zero] at lim
  filter_upwards [lim.eventually_lt_const he] with n hn
  intro k hk f op
  apply lt_of_le_of_lt (concentration_bound (Bits k) (prob_nonneg hp)
    (normalized hs n) op (typical p δ n))
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by norm_num)) hn
  rw [dimension,div_le_iff₀ (exp_pos _),← exp_add]
  refine (size_bound hp hs δ n).trans (exp_le_exp.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_right hk log_two.le]

/-- Below the entropy, even probabilistic product Kraus operations
have vanishing total fidelity for dilution. -/
theorem dilution_converse (hr : r < bits p) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≤ (n:ℝ)*r →
      ∀ f, Possible (pairs (Bits k) (Word D n)) (input (Bits k) (prob p (n := n))) f → f < ε := by
  have h := (lt_div_iff₀ log_two).mp hr
  let δ := (shannon 1 p - r*log 2)/2
  have hd : 0 < δ := by unfold δ; linarith
  have hδ : 0 < shannon 1 p - δ - r*log 2 := by unfold δ; linarith
  have lim := ((gap hδ).add (Schumacher.concentration hp hs hd)).const_mul 2
  rw [zero_add,mul_zero] at lim
  filter_upwards [lim.eventually_lt_const he] with n hn
  intro k hk f op
  apply lt_of_le_of_lt (dilution_bound (Bits k) (prob_nonneg hp) op
    (typical p δ n) (exp_pos _).le (fun _ hi => (spectral_interval hi).2))
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by norm_num)) hn
  rw [dimension,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hk log_two.le]

/-- Zero singlets are always achievable, including for product inputs. -/
theorem zero_rate (n : ℕ) :
    Direct (input (Bits 0) (prob p (n := n))) (pairs (Bits 0) (Word D n)) 1 := by
  have pos : Nonempty D := (Finset.nonempty_of_sum_ne_zero
    (hs.trans_ne one_ne_zero)).to_subtype.map Subtype.val
  have one := normalized hs n
  have b (i : Word D n) (_ : i ∈ Finset.univ) :
      (Fintype.card (Bits 0) : ℝ) * prob p i ≤ ∑ j, prob p (n := n) j := by
    simpa only [dimension, Nat.cast_zero,zero_mul,exp_zero,one_mul] using
      Finset.single_le_sum (f := prob p) (fun j _ => prob_nonneg hp j) (Finset.mem_univ i)
  exact one ▸ concentrate (Bits 0) (prob_nonneg hp) Finset.univ (one.symm ▸ one_pos) b

end
end FromAxioms.SingletRates
