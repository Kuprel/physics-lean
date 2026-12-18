import math.BellMomentBounds
import math.VisibilitySeries
import math.WernerVisibility

/-!
# A determinant series for the projective visibility with no certificate hypothesis

This uses a rational Cartesian grid and even powers on the dual side.
Its finite determinants differ from the Legendre moment matrices. Both
constructions use the same scalar convergence lemma. No evaluation of
the order-three constant or numerical lower bound is assumed here.
-/

namespace Theory.MomentVisibility
open BellMoments BellGrid WernerLocality GrothendieckThree VisibilitySeries
noncomputable section

def precision (d : ℕ) := 24*d^2

def budget (N : ℕ) : ℕ :=
  2*size N + (2*(N*size N*size N)+1)*size N*size N + 1

def degree (d : ℕ) := d^2 * budget (precision d)

theorem label_count (N : ℕ) : 1 + Fintype.card (Label N) ≤ 2^budget N := by
  let a := 2*(N*size N*size N)+1
  have h : Fintype.card (Label N) = (a^size N)^size N := by
    simp only [Label,BellEnumeration.Weights,Code,Fintype.card_fun,Fintype.card_fin,a]
  have hu : (a^size N)^size N ≤ 2^(a*size N*size N) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := a)).le _) _
  have h₂ : 1 ≤ 2^(a*size N*size N) := Nat.one_le_pow _ _ (by decide)
  rw [h]
  refine le_trans (b := 2^(a*size N*size N+1)) ?_ (Nat.pow_le_pow_right (by decide) ?_)
  · rw [pow_succ]; omega
  · unfold budget
    dsimp only [a]
    omega

theorem sign_count (N : ℕ) : 1 + Fintype.card (Assignment N) ≤ 2^budget N := by
  have h : Fintype.card (Assignment N) = 2^(2*size N) := by
    simp only [Assignment,BellEnumeration.Signs,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_bool,two_mul,pow_add]
  rw [h]
  refine le_trans (b := 2^(2*size N+1)) ?_ (Nat.pow_le_pow_right (by decide) ?_)
  · have ht : 1 ≤ 2^(2*size N) := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ]; omega
  · unfold budget; omega

theorem count_bound {d c : ℕ} (hd : 0 < d)
    (h : 1+c ≤ 2^budget (precision d)) :
    1+(c:ℝ) ≤ (1+1/(d:ℝ)^2)^(degree d*2) := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have h₂ : (2:ℝ) ≤ (1+1/(d:ℝ)^2)^(d^2) := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith [show (0:ℝ) ≤ 1/(d:ℝ)^2 by positivity]) _)
    rw [Nat.cast_pow]
    field_simp
    linarith
  calc
    _ ≤ (2:ℝ)^budget (precision d) := by exact_mod_cast h
    _ ≤ ((1+1/(d:ℝ)^2)^(d^2))^budget (precision d) :=
      pow_le_pow_left₀ (by norm_num) h₂ _
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by simp) (by unfold degree; omega)

theorem scale_error {d : ℝ} (h : 1 ≤ d) :
    gamma d ^ 2 * ((1+1/d^2)*(1+1/(24*d^2))+9/(24*d^2)) ≤ 1 := by
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le h
  unfold gamma
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

def valueAt (d : ℕ) := coefficient (precision d) (degree d)

theorem enclosure {d : ℕ} (hd : 0 < d) :
    gamma d ^ 2 * valueAt d ≤ projectiveVisibility ∧
    projectiveVisibility ≤ (1+1/(d:ℝ)^2)*valueAt d := by
  have hk : 0 < degree d := by unfold degree budget; positivity
  have hn : 0 < precision d := by unfold precision; positivity
  have ha : (1:ℝ) ≤ 1+1/(d:ℝ)^2 := by simp
  have hK := zero_lt_one.trans_le K_bounds.1
  have hu := score_upper hk ha (count_bound hd (label_count (precision d)))
  have hl := score_lower hn hk ha (count_bound hd (sign_count (precision d)))
  let s := score (precision d) (degree d)
  have hs : 1 ≤ s := score_ge hk _
  have hp : 0 < s := zero_lt_one.trans_le hs
  have ht : K ≤ ((1+1/(d:ℝ)^2)*(1+1/(24*(d:ℝ)^2))+9/(24*(d:ℝ)^2))*s := by
    rw [add_mul]
    rw [show (precision d : ℝ) = 24*(d:ℝ)^2 by simp [precision]] at hl
    exact hl.trans (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hs))
  rw [certified.1,valueAt,coefficient_eq]
  change gamma d ^ 2 * (1/s) ≤ 1/K ∧ 1/K ≤ (1+1/(d:ℝ)^2)*(1/s)
  rw [← mul_div_assoc,mul_one,← mul_div_assoc,mul_one,
    div_le_div_iff₀ hp hK,div_le_div_iff₀ hK hp,one_mul]
  refine ⟨?_,hu⟩
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left hp.le (scale_error (by exact_mod_cast hd))

def terms (j : ℕ) := valueAt (2^j)

theorem bounds : Encloses terms projectiveVisibility := by
  intro j
  have h := enclosure (d := 2^j) (by positivity)
  push_cast at h
  exact h

theorem visibility_range : 0 < projectiveVisibility ∧ projectiveVisibility ≤ 1 := by
  rw [certified.1]
  have hK := zero_lt_one.trans_le K_bounds.1
  exact ⟨by positivity,(div_le_one hK).mpr K_bounds.1⟩

def thresholdValue :=
  partialValue terms 0 + ∑' j, (partialValue terms (j+1) - partialValue terms j)

theorem exact_series : projectiveVisibility = thresholdValue :=
  series visibility_range.1 visibility_range.2 bounds

theorem positive_increment (j : ℕ) :
    partialValue terms j < partialValue terms (j+1) :=
  increasing visibility_range.1 bounds j

theorem truncation (j : ℕ) :
    0 ≤ projectiveVisibility - partialValue terms j ∧
    projectiveVisibility - partialValue terms j ≤ 10 * (1/4 : ℝ)^j :=
  remainder visibility_range.1.le visibility_range.2 bounds j

theorem locality {v : ℝ} (hv : 0 ≤ v) :
    ProjectorLocal (NoisyBell.state v) ↔ v ≤ thresholdValue := by
  rw [projective_threshold hv, ← exact_series, certified.1]

theorem endpoint : ProjectorLocal (NoisyBell.state thresholdValue) :=
  (locality (exact_series ▸ visibility_range.1.le : 0 ≤ thresholdValue)).mpr le_rfl

theorem povm_upper : povmVisibility ≤ thresholdValue :=
  povm_le.trans_eq exact_series

end
end Theory.MomentVisibility
