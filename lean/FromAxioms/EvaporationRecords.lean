import FromAxioms.EvaporationLimit
import Mathlib.Tactic.Positivity

/-!
# What energy conservation says about unobserved records

In a regulated model split a joint amplitude into the empty hidden
state and finitely many orthogonal alternatives. The accessible output
includes all modes in the original asymptotic region. A hidden label
denotes a degree of freedom outside that output, even if its energy is
small. Neither this split nor its spectral properties follow from GR here.
-/

namespace FromAxioms.EvaporationRecords
open Filter EvaporationEndpoint
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Global probability conservation is imposed on the joint evolution.
The reduced radiation map need not be isometric. -/
structure Emission (H K J : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [Fintype J] where
  empty : H →ₗ[ℂ] K
  branch : J → H →ₗ[ℂ] K
  cost : J → ℝ
  nonneg : ∀ j, 0 ≤ cost j
  remnants : Finset J
  balance : ∀ ψ, ‖empty ψ‖ ^ 2 + (∑ j, ‖branch j ψ‖ ^ 2) = ‖ψ‖ ^ 2

namespace Emission
variable {J : Type} [Fintype J] (S : Emission H K J)

def probability (ψ : H) := ∑ j, ‖S.branch j ψ‖ ^ 2

def residual (ψ : H) := ∑ j, S.cost j * ‖S.branch j ψ‖ ^ 2

def remnant (ψ : H) := ∑ j ∈ S.remnants, ‖S.branch j ψ‖ ^ 2

/-- Includes nonempty labels of exactly zero energy. -/
def soft (ψ : H) (δ : ℝ) :=
  ∑ j, if S.cost j < δ then ‖S.branch j ψ‖ ^ 2 else 0

def clean (ψ χ : H) (x y : K) :=
  ⟪x, S.empty ψ⟫_ℂ * ⟪S.empty χ, y⟫_ℂ

/-- Partial trace over all unobserved labels, including the empty state. -/
def radiation (ψ χ : H) (x y : K) :=
  S.clean ψ χ x y + ∑ j, ⟪x, S.branch j ψ⟫_ℂ * ⟪S.branch j χ, y⟫_ℂ

theorem probability_nonneg (ψ : H) : 0 ≤ S.probability ψ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem remnant_le (ψ : H) : S.remnant ψ ≤ S.probability ψ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem soft_le (ψ : H) (δ : ℝ) : S.soft ψ δ ≤ S.probability ψ := by
  unfold soft probability
  apply Finset.sum_le_sum
  intro j _
  split
  · exact le_rfl
  · exact sq_nonneg _

/-- Split the probability at an arbitrary positive energy threshold. -/
theorem probability_le (ψ : H) {δ : ℝ} (hδ : 0 < δ) :
    S.probability ψ ≤ S.soft ψ δ + S.residual ψ / δ := by
  unfold probability soft residual
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  split
  · exact le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (S.nonneg j) (sq_nonneg _)) hδ.le)
  · next h =>
    rw [zero_add, le_div_iff₀ hδ, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt h) (sq_nonneg _)

theorem contraction (ψ : H) : ‖S.empty ψ‖ ≤ ‖ψ‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (le_add_of_nonneg_right (S.probability_nonneg ψ)).trans_eq (S.balance ψ)

theorem clean_channel : Channel S.clean := by
  constructor
  · intro χ y
    refine ⟨⟪S.empty χ, y⟫_ℂ • S.empty, fun ψ x => ?_⟩
    rw [clean, LinearMap.smul_apply, inner_smul_right, mul_comm]
  · intro ψ χ x y
    rw [clean, clean, map_mul, inner_conj_symm, inner_conj_symm, mul_comm]
  · intro ψ x
    rw [clean, ← inner_conj_symm (S.empty ψ) x, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _

theorem clean_bound (ψ χ : H) (x y : K) :
    ‖S.clean ψ χ x y‖ ≤ ‖ψ‖ * (‖χ‖ * ‖y‖) * ‖x‖ := by
  rw [clean, norm_mul]
  have h₁ := (norm_inner_le_norm (𝕜 := ℂ) x (S.empty ψ)).trans
    (mul_le_mul_of_nonneg_left (S.contraction ψ) (norm_nonneg _))
  have h₂ := (norm_inner_le_norm (𝕜 := ℂ) (S.empty χ) y).trans
    (mul_le_mul_of_nonneg_right (S.contraction χ) (norm_nonneg _))
  exact (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- No assumption about phases or the number of hidden labels is needed. -/
theorem kernel_error (ψ χ : H) (x y : K) :
    ‖S.radiation ψ χ x y - S.clean ψ χ x y‖ ≤
      ‖x‖ * ‖y‖ * (S.probability ψ + S.probability χ) := by
  rw [radiation, add_sub_cancel_left, probability, probability, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [norm_mul]
  have h : ‖S.branch j ψ‖ * ‖S.branch j χ‖ ≤
      ‖S.branch j ψ‖ ^ 2 + ‖S.branch j χ‖ ^ 2 := by
    nlinarith [sq_nonneg (‖S.branch j ψ‖ - ‖S.branch j χ‖),
      mul_nonneg (norm_nonneg (S.branch j ψ)) (norm_nonneg (S.branch j χ))]
  refine (mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = ‖x‖ * ‖y‖ * (‖S.branch j ψ‖ * ‖S.branch j χ‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

end Emission

variable {α : Type} {J : α → Type} [∀ n, Fintype (J n)] {L : Filter α}
    {S : ∀ n, Emission H K (J n)} {Φ : H → H → K → K → ℂ}

/-- First choose a fixed low-energy window, then take the physical limit.
Choosing the window after seeing the regulator would miss soft records. -/
def SoftControl (L : Filter α) (S : ∀ n, Emission H K (J n)) : Prop :=
  ∀ ψ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in L, (S n).soft ψ δ < ε

/-- When the mean unobserved energy vanishes, uniform control at zero
is exactly what is needed for the nonempty probability to vanish. -/
theorem soft_iff (he : ∀ ψ, Tendsto (fun n => (S n).residual ψ) L (𝓝 0)) :
    SoftControl L S ↔ ∀ ψ, Tendsto (fun n => (S n).probability ψ) L (𝓝 0) := by
  constructor
  · intro hs ψ
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hlow⟩ := hs ψ (ε / 2) (half_pos hε)
    have hhigh : Tendsto (fun n => (S n).residual ψ / δ) L (𝓝 0) := by
      simpa using (he ψ).div_const δ
    filter_upwards [hlow, hhigh.eventually (gt_mem_nhds (half_pos hε))] with n hn hn'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ((S n).probability_nonneg ψ)]
    exact ((S n).probability_le ψ hδ).trans_lt
      ((add_lt_add hn hn').trans_eq (add_halves ε))
  · intro hp ψ ε hε
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [(hp ψ).eventually (gt_mem_nhds hε)] with n hn
    exact ((S n).soft_le ψ 1).trans_lt hn

theorem remnant_zero (hp : ∀ ψ, Tendsto (fun n => (S n).probability ψ) L (𝓝 0))
    (ψ : H) : Tendsto (fun n => (S n).remnant ψ) L (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hp ψ)
  · intro n
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact fun n => (S n).remnant_le ψ

theorem vacuum_limit (hp : ∀ ψ, Tendsto (fun n => (S n).probability ψ) L (𝓝 0))
    (hf : MatrixLimit L (fun n => (S n).radiation) Φ) :
    MatrixLimit L (fun n => (S n).clean) Φ := by
  intro ψ χ x y
  have hd : Tendsto (fun n => (S n).radiation ψ χ x y - (S n).clean ψ χ x y) L (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hz := ((hp ψ).add (hp χ)).const_mul (‖x‖ * ‖y‖)
    rw [add_zero, mul_zero] at hz
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun _ => norm_nonneg _) (fun n => (S n).kernel_error ψ χ x y)
  simpa only [sub_zero, sub_sub_cancel] using (hf ψ χ x y).sub hd

end
end FromAxioms.EvaporationRecords
