import FromAxioms.AreaCapacity

/-!
# A finite readout on a fixed sheet

A uniform message produces one symbol in each cell. The cells may be highly
correlated. If the message can be reconstructed from their joint output, the
sum of the individual Shannon entropies covers the record. To use this with
a geometric sheet one still needs a physical detector and a bound on each
cell's entropy by its integrated flux.
-/
namespace FromAxioms.RecordCrossing
open Real MeasureTheory AreaCapacity LightSheets Raychaudhuri
noncomputable section

variable {W : ℕ} {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α]
variable (code : Fin W → ι → α)

def marginal (i : ι) (a : α) : ℝ :=
  ∑ w, if code w i = a then (W : ℝ)⁻¹ else 0

omit [Fintype ι] in
private theorem total (h : 0 < W) (i : ι) : ∑ a, marginal code i a = 1 := by
  unfold marginal
  rw [Finset.sum_comm]
  simp [h.ne']

omit [Fintype ι] [Fintype α] in
private theorem support (h : 0 < W) (i : ι) (w : Fin W) :
    0 < marginal code i (code w i) := by
  apply Finset.sum_pos' (fun _ _ => by split <;> positivity)
  exact ⟨w, Finset.mem_univ _, by simp; positivity⟩

omit [Fintype ι] in
private theorem marginal_entropy (i : ι) :
    Shannon.shannon 1 (marginal code i) =
      -(W : ℝ)⁻¹ * ∑ w, log (marginal code i (code w i)) := by
  unfold Shannon.shannon
  conv_lhs => enter [2,2,a,1]; unfold marginal
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Finset.mul_sum]

/-- Entropy subadditivity specialized to a lossless, possibly redundant code. -/
theorem lossless (h : 0 < W) (inj : Function.Injective code) :
    recordEntropy W ≤ ∑ i, Shannon.shannon 1 (marginal code i) := by
  classical
  have hw : 0 < (W : ℝ) := by exact_mod_cast h
  let P (v : ι → α) := ∏ i, marginal code i (v i)
  have hp : ∑ w, P (code w) ≤ 1 := by
    rw [← Finset.sum_image inj.injOn]
    calc
      _ ≤ ∑ v, P v := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun v _ _ => Finset.prod_nonneg fun i _ =>
          Finset.sum_nonneg fun _ _ => by split <;> positivity
      _ = 1 := by
        unfold P
        rw [← Fintype.prod_sum]
        simp [total code h]
  have hlog (w : Fin W) : log W + (∑ i, log (marginal code i (code w i))) ≤
      (W : ℝ) * P (code w) - 1 := by
    have hpos : 0 < P (code w) :=
      Finset.prod_pos fun i _ => support code h i w
    have l := log_le_sub_one_of_pos (mul_pos hw hpos)
    rw [log_mul hw.ne' hpos.ne'] at l
    unfold P at l
    rwa [log_prod (fun i _ => (support code h i w).ne')] at l
  have b := Finset.sum_le_sum (s := Finset.univ) (fun w _ => hlog w)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at b
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at b
  simp_rw [record_entropy h, marginal_entropy]
  rw [← Finset.mul_sum, Finset.sum_comm, neg_mul, ← mul_neg, ← div_eq_inv_mul,
    le_div_iff₀ hw]
  linarith [mul_le_mul_of_nonneg_left hp hw.le]

/-- Construct the project's actual crossing with the specified beams and area. -/
def crossing [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {G ℏ A : ℝ} (B : ι → Beam) (L : ι → ℝ) (h : 0 < W)
    (read : (ι → α) → Fin W) (decodes : Function.LeftInverse read code)
    (rays : ∀ i, (B i).Evolution G ℏ (L i) ∧ 0 < L i ∧
        (B i).s 0 = 0 ∧ expansion (B i).J (B i).V 0 ≤ 0)
    (area : ∑ i, (B i).area 0 = A)
    (localBound : ∀ i, Shannon.shannon 1 (marginal code i) ≤ (B i).entropy (L i)) :
    Crossing G ℏ A W where
  X := ι
  μ := Measure.count
  B := B
  L := L
  rays := ae_of_all _ rays
  hs := Integrable.of_finite
  ha := Integrable.of_finite
  hb := Integrable.of_finite
  area := by rwa [integral_count]
  through := by
    rw [integral_count]
    exact (lossless code h decodes.injective).trans (Finset.sum_le_sum fun i _ => localBound i)

/-- For a single cut with unrestricted joint encoding and decoding, the
integer bit constraint is necessary and sufficient. Routing through a network
with several successive cuts is a further condition. -/
theorem cut_iff (b : ℕ) (capacity : ι → ℕ) :
    (∃ (send : Fin (2 ^ b) → ∀ i, Fin (2 ^ capacity i))
      (read : (∀ i, Fin (2 ^ capacity i)) → Fin (2 ^ b)), Function.LeftInverse read send) ↔
      b ≤ ∑ i, capacity i := by
  classical
  have card : Fintype.card (Fin (2 ^ b)) ≤ Fintype.card (∀ i, Fin (2 ^ capacity i)) ↔
      b ≤ ∑ i, capacity i := by
    rw [Fintype.card_fin, Fintype.card_pi]
    simp only [Fintype.card_fin, Finset.prod_pow_eq_pow_sum, Nat.pow_le_pow_iff_right
      (show 1 < 2 by decide)]
  constructor
  · rintro ⟨f,_,h⟩
    exact card.mp (Fintype.card_le_of_injective f h.injective)
  · intro h
    let : NeZero (2 ^ b : ℕ) := ⟨by positivity⟩
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (card.mpr h)
    exact ⟨f,_,Function.leftInverse_invFun f.injective⟩

end
end FromAxioms.RecordCrossing
