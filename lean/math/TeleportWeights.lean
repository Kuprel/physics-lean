import math.TeleportBounds

/-!
# Exact teleportation forces input-independent messages

The averaged identity channel has a one-dimensional Choi range. Even if
a branch is a sum of many noisy operations, each corrected branch must
therefore be a fixed multiple of the identity. Hiding before decoding
then bounds each probability and the Shannon entropy of the message.
-/
namespace Theory.Teleport
noncomputable section
open Matrix QuantumChannels QuantumCode StateAutomorphisms
open scoped ComplexOrder

variable {ι β κ : Type} [Fintype ι] [DecidableEq ι] [Fintype β]
  [Fintype κ] [Nonempty ι]
variable {send : κ → Choi.Map ι β} {recover : κ → Choi.Map β ι}
local notation "M" => Matrix ι ι ℂ

omit [Fintype β] in
/-- Only complete positivity of the corrected branches and the averaged
identity on densities are used to obtain the branchwise identity. -/
theorem Exact.branchwise (he : Exact send recover)
    (pos : ∀ j, Choi.CP ((recover j).comp (send j))) :
    ∃ p : κ → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
      ∀ j (X : M), recover j (send j X) = (p j : ℂ) • X := by
  choose d K e using fun j => Choi.kraus.mp (pos j)
  let W (s : Σ j, Fin (d j)) := K s.1 s.2
  have ident (X : M) : evolve W X = (1 : ℂ) • X := by
    rw [one_smul,evolve,Fintype.sum_sigma]
    refine Eq.trans ?_ (he.linear X)
    refine Finset.sum_congr rfl fun j _ => ?_
    change evolve (K j) X = ((recover j).comp (send j)) X
    rw [e j]
    rfl
  choose z hz using scalar_kraus W ident
  let p (j : κ) : ℝ := ∑ i : Fin (d j), Complex.normSq (z ⟨j,i⟩)
  have correct (j : κ) (X : M) : recover j (send j X) = (p j : ℂ) • X := by
    change ((recover j).comp (send j)) X = _
    rw [e j]
    change evolve (K j) X = _
    unfold p
    rw [Complex.ofReal_sum,Finset.sum_smul,evolve]
    refine Finset.sum_congr rfl fun i _ => ?_
    change W ⟨j,i⟩ * X * (W ⟨j,i⟩)ᴴ = _
    rw [hz,conjTranspose_smul,conjTranspose_one,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_smul,Complex.star_def,
      Complex.mul_conj]
  refine ⟨p,fun j => Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _),?_,correct⟩
  obtain ⟨a⟩ := ‹Nonempty ι›
  have s := he.linear 1
  simp_rw [correct,← Finset.sum_smul] at s
  have u := congrArg (fun X : M => X a a) s
  simpa [← Complex.ofReal_sum] using u

/-- A distribution determined by the maps, independent of the input. -/
def message (send : κ → Choi.Map ι β) (recover : κ → Choi.Map β ι) (j : κ) : ℝ :=
  overlap ((recover j).comp (send j)) / (Fintype.card ι : ℝ)^2

theorem distribution (h : Hidden send recover) (he : Exact send recover) :
    let p := message send recover
    (∑ j, p j) = 1 ∧ ∀ j, 0 ≤ p j ∧ p j ≤ ((Fintype.card ι : ℝ)^2)⁻¹ ∧
      (∀ X ∈ densities ι, (send j X).trace = (p j : ℂ)) ∧
      ∀ X, recover j (send j X) = (p j : ℂ) • X := by
  obtain ⟨p,hp,s,c⟩ := he.branchwise (fun j => cascade (h.positive j) (h.channel j))
  have dn : 0 < (Fintype.card ι : ℝ)^2 := by positivity
  have eq (j : κ) : message send recover j = p j := by
    rw [message,overlap_scale _ (a := p j) (c j),Complex.ofReal_re]
    exact mul_div_cancel_left₀ _ dn.ne'
  dsimp only
  simp_rw [eq]
  refine ⟨s,fun j => ⟨hp j,?_,?_,c j⟩⟩
  · rw [← eq j,message,← one_div]
    exact div_le_div_of_nonneg_right (h.one_label j) dn.le
  · intro X hx
    rw [← (h.channel j).tp,c,trace_smul,hx.2,smul_eq_mul,mul_one]

theorem optimal_uniform (h : Hidden send recover) (he : Exact send recover)
    (card : Fintype.card κ = Fintype.card ι ^ 2) (j : κ) :
    message send recover j = ((Fintype.card ι : ℝ)^2)⁻¹ := by
  obtain ⟨s,b⟩ := distribution h he
  refine ((b j).2.1).eq_of_not_lt fun lt => ?_
  have lt' := Finset.sum_lt_sum (s := Finset.univ)
    (fun i _ => (b i).2.1) ⟨j,Finset.mem_univ j,lt⟩
  rw [s,Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,Nat.cast_pow,
    mul_inv_cancel₀ (by positivity)] at lt'
  exact lt_irrefl _ lt'

/-- Natural logarithms. In bits this is twice the base-two logarithm
of the input dimension. Extra unused labels have zero cost. -/
theorem message_entropy (h : Hidden send recover) (he : Exact send recover) :
    2 * Real.log (Fintype.card ι) ≤ Shannon.shannon 1 (message send recover) := by
  obtain ⟨s,b⟩ := distribution h he
  let p := message send recover
  let d := (Fintype.card ι : ℝ)
  have le (j : κ) : p j * Real.log (p j) ≤ p j * Real.log ((d^2)⁻¹) := by
    rcases (b j).1.eq_or_lt with e | lt
    · change 0 = p j at e
      rw [← e,zero_mul,zero_mul]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log lt (b j).2.1) lt.le
  have u := Finset.sum_le_sum (s := Finset.univ) fun j _ => le j
  change ∑ j, p j = 1 at s
  rw [← Finset.sum_mul,s,one_mul,Real.log_inv,Real.log_pow] at u
  change 2 * Real.log d ≤ -1 * ∑ j, p j * Real.log (p j)
  norm_num at u ⊢
  linarith

end
end Theory.Teleport
