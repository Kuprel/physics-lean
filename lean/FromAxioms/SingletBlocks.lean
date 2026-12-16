import FromAxioms.SchmidtConversion

/-!
# Finite-block singlet concentration and dilution

Pad both Schmidt lists with zeros so that both protocols act on the same
two local registers. The singlet register K has 2^k labels for k pairs.
-/
namespace FromAxioms.SingletBlocks
open Real Matrix SchmidtConversion
noncomputable section

variable {D : Type} (K : Type) [Fintype D] [Fintype K] [DecidableEq D] [DecidableEq K]
local notation "L" => (Fintype.card K : ℝ)
local notation "N" => (Fintype.card D : ℝ)

def input (p : D → ℝ) : D ⊕ K → ℝ := Sum.elim p (fun _ => 0)
def pairs (D : Type) : D ⊕ K → ℝ := Sum.elim (fun _ => 0) (fun _ => 1/L)
def restrictTo (p : D → ℝ) (T : Finset D) (i : D) := if i ∈ T then p i else 0

def spread (s : D ⊕ K → ℝ) : Matrix (D ⊕ K) (D ⊕ K) ℝ :=
  Matrix.of (fun i => Sum.elim (fun _ => (1 - L*s i)/N) (fun _ => s i))

variable [Nonempty D] [Nonempty K]
variable {p : D → ℝ}

omit [Nonempty K] in
theorem stochastic {s : D ⊕ K → ℝ} (h : ∀ i, 0 ≤ s i) (sum : ∑ i, s i = 1)
    (cap : ∀ i, L*s i ≤ 1) : spread K s ∈ doublyStochastic ℝ (D ⊕ K) := by
  have dpos : 0 < N := by positivity
  refine mem_doublyStochastic_iff_sum.mpr ⟨?_,?_,?_⟩
  · intro i j
    cases j
    · exact div_nonneg (sub_nonneg.mpr (cap i)) dpos.le
    exact h i
  · intro i
    simp only [spread,Fintype.sum_sum_type,of_apply,Sum.elim_inl,Sum.elim_inr,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [mul_div_cancel₀ _ dpos.ne']
    ring
  intro j
  cases j
  · simp only [spread,of_apply,Sum.elim_inl,← Finset.sum_div,Finset.sum_sub_distrib,
      ← Finset.mul_sum,sum,Finset.sum_const,Finset.card_univ,Fintype.card_sum,nsmul_eq_mul,
      Nat.cast_add]
    field_simp
    ring
  exact sum

omit [DecidableEq D] [DecidableEq K] [Nonempty D] [Nonempty K] [Fintype D] [Fintype K] in
theorem input_pos (hp : ∀ i, 0 ≤ p i) : ∀ i, 0 ≤ input K p i
  | .inl i => hp i
  | .inr _ => le_rfl

omit [DecidableEq D] [DecidableEq K] [Nonempty D] [Nonempty K] [Fintype D] in
theorem pairs_pos (i : D ⊕ K) : 0 ≤ pairs K D i := by
  cases i <;> simp [pairs]

omit [DecidableEq D] [DecidableEq K] [Nonempty D] in
theorem pairs_sum : ∑ i, pairs K D i = 1 := by
  simp [pairs,Fintype.sum_sum_type]

omit [DecidableEq K] [Nonempty D] [Nonempty K] in
theorem clipped_sum (p : D → ℝ) (T : Finset D) :
    ∑ i, input K (restrictTo p T) i = ∑ i ∈ T, p i := by
  simp [input,Fintype.sum_sum_type,restrictTo,Finset.sum_ite_mem]

/-- A high-probability set with no large atom can be flattened. -/
theorem concentrate (hp : ∀ i, 0 ≤ p i) (T : Finset D) (h : 0 < ∑ i ∈ T, p i)
    (cap : ∀ i ∈ T, L*p i ≤ ∑ j ∈ T, p j) :
    Direct (input K p) (pairs K D) (∑ i ∈ T, p i) := by
  let a := ∑ i ∈ T, p i
  let t := fun i => a * pairs K D i
  let s := fun i => input K (restrictTo p T) i / a
  have ha : 0 < a := h
  have hk : 0 < L := by positivity
  have pos (i : D) : 0 ≤ restrictTo p T i := by unfold restrictTo; split; exact hp _; exact le_rfl
  have hs (i) : 0 ≤ s i := div_nonneg (input_pos K pos i) ha.le
  have ss : ∑ i, s i = 1 := by unfold s; rw [← Finset.sum_div,clipped_sum]; exact div_self ha.ne'
  have b (i) : L * s i ≤ 1 := by
    unfold s
    rw [← mul_div_assoc,div_le_one ha]
    cases i with
    | inl x =>
      change L * restrictTo p T x ≤ a
      unfold restrictTo
      split
      · exact cap _ ‹_›
      rw [mul_zero]; exact ha.le
    | inr _ => simpa [input] using ha.le
  have pr (i) : 0 ≤ t i := mul_nonneg ha.le (pairs_pos _ _)
  have le (i) : (spread K s *ᵥ t) i ≤ input K p i := by
    simp only [mulVec,dotProduct,spread,t,pairs,of_apply,Fintype.sum_sum_type,Sum.elim_inl,
      Sum.elim_inr,mul_zero,Finset.sum_const_zero,zero_add,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [show L * (s i * (a * (1/L))) = input K (restrictTo p T) i by unfold s; field_simp]
    cases i with
    | inl x => by_cases hx : x ∈ T <;> simp [input,restrictTo,hx,hp x]
    | inr _ => exact le_rfl
  have e : (∑ i, √(pairs K D i) * √(t i))^2 = a := by
    have one (i) : √(pairs K D i) * √(t i) = √a * pairs K D i := by
      rw [show t i = a * pairs K D i from rfl,sqrt_mul ha.le,mul_left_comm,← sq,sq_sqrt (pairs_pos _ _)]
    simp only [one,← Finset.mul_sum,pairs_sum,mul_one,sq_sqrt ha.le]
  change Direct _ _ a
  rw [← e]
  exact from_mixture (q := pairs K D) (input_pos K hp) pr (stochastic K hs ss b) le

/-- A set of no more than L labels can be populated from L equal
coefficients. The fidelity includes the overlap with the original vector. -/
theorem dilute (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (T : Finset D)
    (cap : (T.card : ℝ) ≤ L) :
    Direct (pairs K D) (input K p) ((∑ i ∈ T, p i)^2) := by
  have hk : 0 < L := by positivity
  let t := input K (restrictTo p T)
  let r := (T.card : ℝ) / L
  have hr : r ≤ 1 := (div_le_one hk).mpr cap
  have hr' : 0 ≤ r := by unfold r; positivity
  let s : D ⊕ K → ℝ := Sum.elim (fun x => if x ∈ T then 1/L else 0) (fun _ => (1-r)/L)
  have pos (i) : 0 ≤ s i := by
    cases i with
    | inl x => by_cases h : x ∈ T <;> simp [s,h,hk.le]
    | inr _ => exact div_nonneg (sub_nonneg.mpr hr) hk.le
  have sum : ∑ i, s i = 1 := by
    simp only [s,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_ite_mem,
      Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    rw [mul_div_cancel₀ _ hk.ne',← mul_div_assoc,mul_one]
    unfold r
    ring
  have b (i) : L*s i ≤ 1 := by
    cases i with
    | inl x => by_cases h : x ∈ T <;> simp [s,h]
    | inr _ => simp [s,mul_div_cancel₀ _ hk.ne',hr']
  have ds : (spread K s)ᵀ ∈ doublyStochastic ℝ (D ⊕ K) := by
    obtain ⟨a,c,d⟩ := mem_doublyStochastic_iff_sum.mp (stochastic K pos sum b)
    exact mem_doublyStochastic_iff_sum.mpr ⟨fun i j => a j i,d,c⟩
  have pr : ∀ i, 0 ≤ t i := input_pos K (fun i => by unfold restrictTo; split; exact hp _; exact le_rfl)
  have le (i) : ((spread K s)ᵀ *ᵥ t) i ≤ pairs K D i := by
    have z (j) : (spread K s) j i * t j = pairs K D i * t j := by
      cases j with
      | inr _ => simp [t,input]
      | inl x =>
        by_cases h : x ∈ T
        · cases i <;> simp [spread,s,h,pairs]
        simp [t,input,restrictTo,h]
    simp only [mulVec,dotProduct,transpose_apply,z,← Finset.mul_sum]
    unfold t
    rw [clipped_sum]
    exact mul_le_of_le_one_right (pairs_pos _ _) ((Finset.sum_le_univ_sum_of_nonneg hp).trans_eq hs)
  have e (i) : √(input K p i) * √(t i) = t i := by
    cases i with
    | inl x => by_cases h : x ∈ T <;> simp [input,t,restrictTo,h,← sq,sq_sqrt (hp x)]
    | inr _ => simp [input,t]
  have d := from_mixture (q := input K p) (pairs_pos K) pr ds le
  simp only [e] at d
  unfold t at d
  rw [clipped_sum] at d
  exact d

omit [Nonempty D] [Nonempty K] [Fintype K] in
theorem decomposition (p : D → ℝ) (T : Finset D) :
    ket (input K p) = ket (input K (restrictTo p T)) + ket (input K (restrictTo p Tᶜ)) := by
  rw [ket,ket,ket,diagonal_add]
  congr 1
  funext i
  cases i with
  | inl x => by_cases h : x ∈ T <;> simp [input,restrictTo,h]
  | inr _ => simp [input]

omit [Nonempty D] [Nonempty K] in
theorem clipped_rank (p : D → ℝ) (T : Finset D) :
    (ket (input K (restrictTo p T))).rank ≤ T.card := by
  refine (rank_le_card_of_support_subset _ (T.map Function.Embedding.inl) ?_).trans_eq
    (Finset.card_map _)
  rw [Function.support_subset_iff']
  intro i h
  funext j
  cases i with
  | inl x =>
    have e : x ∉ T := by simpa using h
    simp [Matrix.row,ket,diagonal_apply,input,restrictTo,e]
  | inr _ => simp [Matrix.row,ket,diagonal_apply,input]

omit [Nonempty D] [Nonempty K] in
theorem pairs_rank : (ket (pairs K D)).rank ≤ Fintype.card K := by
  refine (rank_le_card_of_support_subset _ (Finset.univ.map Function.Embedding.inr) ?_).trans_eq
    ((Finset.card_map _).trans Finset.card_univ)
  rw [Function.support_subset_iff']
  intro i h
  cases i with
  | inl x => funext j; simp [Matrix.row,ket,diagonal_apply,pairs]
  | inr _ => simp at h

omit [Nonempty D] [Nonempty K] [DecidableEq K] [Fintype D] [Fintype K] in
theorem restricted (hp : ∀ i, 0 ≤ p i) (T : Finset D) :
    ∀ i, 0 ≤ input K (restrictTo p T) i :=
  input_pos K (fun i => by unfold restrictTo; split; exact hp _; exact le_rfl)

omit [Nonempty D] in
theorem concentration_bound (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {f : ℝ} (h : Possible (input K p) (pairs K D) f) (T : Finset D) :
    f ≤ 2 * ((T.card : ℝ) / L + ∑ i ∈ Tᶜ, p i) := by
  have hx : mass (ket (input K (restrictTo p T))) ≤ 1 := by
    rw [mass_ket (restricted K hp T),clipped_sum]
    exact (Finset.sum_le_univ_sum_of_nonneg hp).trans_eq hs
  have q (i : D ⊕ K) : pairs K D i ≤ 1 / L := by cases i <;> simp [pairs]
  have b := input_bound h (pairs_pos K) (pairs_sum K) (by positivity) q
    (decomposition K p T) hx (clipped_rank K p T)
  rwa [mass_ket (restricted K hp Tᶜ),clipped_sum,← mul_div_assoc,mul_one] at b

omit [Nonempty D] in
theorem dilution_bound (hp : ∀ i, 0 ≤ p i) {f : ℝ} (h : Possible (pairs K D) (input K p) f)
    (T : Finset D) {b : ℝ} (hb : 0 ≤ b) (cap : ∀ i ∈ T, p i ≤ b) :
    f ≤ 2 * (L*b + ∑ i ∈ Tᶜ, p i) := by
  have hx : mass (ket (pairs K D)) ≤ 1 := by rw [mass_ket (pairs_pos K),pairs_sum]
  have q (i) : input K (restrictTo p T) i ≤ b := by
    cases i with
    | inl x => by_cases e : x ∈ T <;> simp [input,restrictTo,e,hb,fun h => cap x h]
    | inr _ => exact hb
  have e := output_bound h hx (pairs_rank K) (decomposition K p T)
    (restricted K hp T) (restricted K hp Tᶜ) hb q
  rwa [clipped_sum] at e

end
end FromAxioms.SingletBlocks
