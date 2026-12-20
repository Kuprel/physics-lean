import math.EuclideanWordReconstruct

/-!
# A sharp norm modulus in terms of separated scalar records
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open scoped InnerProductSpace
open WightmanDomain Filter Topology

variable {X : Type*} {s : Table X} {i j : X} {c : ℝ}

def Variation (s : Table X) (i j : X) (c : ℝ) :=
  ∀ p q, ‖entry s (.some i) p q - entry s (.some j) p q‖ ≤
    c * (size s (prepend none p) * size s (prepend none q))

def Regular [TopologicalSpace X] (s : Table X) :=
  ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in 𝓝 i, Variation s j i ε

theorem Sample.variation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : Sample X H) (e : ‖M.A i - M.A j‖ ≤ c) : Variation M.table i j c := by
  intro p q
  rw [M.pairing,M.pairing,prepare,prepare,← inner_sub_right,← M.norm,← M.norm]
  let L := M.A i - M.A j
  change ‖⟪_,L _⟫_ℂ‖ ≤ _
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left
    (L.le_of_opNorm_le_of_le e (le_refl _)) (norm_nonneg _)

theorem Sample.regular [TopologicalSpace X] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M : Sample X H) (a : Continuous M.A) : Regular M.table := by
  intro i ε hε
  filter_upwards [Metric.continuous_iff'.mp a i ε hε] with j hj
  rw [dist_eq_norm] at hj
  exact M.variation hj.le

namespace Admissible
variable (h : Admissible s)

theorem sharp (hc : 0 ≤ c) :
    Variation s i j c ↔ ‖h.observable i - h.observable j‖ ≤ c := by
  constructor
  · intro b
    let L := h.observable i - h.observable j
    have k : ∀ x y, ‖⟪x,L y⟫_ℂ‖ ≤ c * (‖x‖ * ‖y‖) := by
      refine (h.smoothedDense i).induction_on₂
        (isClosed_le (continuous_fst.inner (L.continuous.comp continuous_snd)).norm
          (continuous_const.mul (continuous_fst.norm.mul continuous_snd.norm))) ?_
      intro p q
      change ‖⟪h.includePacket (prepend none p), L (h.includePacket (prepend none q))⟫_ℂ‖ ≤
        c * (‖h.includePacket (prepend none p)‖ * ‖h.includePacket (prepend none q)‖)
      rw [h.norm,h.norm,← h.step_apply,← h.step_apply]
      unfold L
      rw [sub_apply,inner_sub_right,h.pairing,h.pairing]
      exact b p q
    apply L.opNorm_le_bound hc
    intro x
    rcases (norm_nonneg (L x)).eq_or_lt with e|e
    · rw [← e]
      exact mul_nonneg hc (norm_nonneg _)
    apply le_of_mul_le_mul_left _ e
    rw [← sq,mul_left_comm]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (L x)).symm.le.trans
      ((Complex.re_le_norm _).trans (k _ _))
  · intro d
    rw [← h.reproduce]
    exact h.sample.variation d

theorem regular_iff [TopologicalSpace X] : Regular s ↔ Continuous h.observable := by
  constructor
  · intro b
    refine Metric.continuous_iff'.mpr fun i ε hε => ?_
    filter_upwards [b i (ε/2) (half_pos hε)] with j hj
    rw [dist_eq_norm]
    exact ((h.sharp (half_pos hε).le).mp hj).trans_lt (half_lt_self hε)
  · intro a
    rw [← h.reproduce]
    exact h.sample.regular a

end Admissible

end
end Theory.EuclideanWord
