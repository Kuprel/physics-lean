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

def terms (j : ℕ) := valueAt (2^j)

end
end Theory.MomentVisibility
