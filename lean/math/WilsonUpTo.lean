import Mathlib
import math.Irreducible

/-!
# Bounds up to a constant

Let f and g be functions on the same set, with values in a normed space and in the real numbers.
`UpTo f g` says that ‖f‖ ≤ C g with a constant C which does not depend on the point. These bounds
are closed under sums, products and means.
-/

set_option autoImplicit false

namespace Theory.WilsonUpTo
open Finset
open scoped BigOperators

variable {D E : Type*} [NormedAddCommGroup E]

/-- The norm of f is at most a constant times g. -/
def UpTo (f : D → E) (g : D → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ d, ‖f d‖ ≤ C * g d

namespace UpTo
variable {f f₁ f₂ : D → E} {g g₁ g₂ : D → ℝ}

theorem of_le (h : ∀ d, ‖f d‖ ≤ g d) : UpTo f g := ⟨1,zero_le_one,fun d => by simpa using h d⟩

theorem trans (h : UpTo f g₁) (k : ∃ C : ℝ, 0 ≤ C ∧ ∀ d, g₁ d ≤ C * g₂ d) : UpTo f g₂ := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨B,hB,k⟩ := k
  exact ⟨C*B,mul_nonneg hC hB,fun d => (h d).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (k d) hC)⟩

theorem mono (h : UpTo f g₁) (k : ∀ d, g₁ d ≤ g₂ d) : UpTo f g₂ :=
  h.trans ⟨1,zero_le_one,fun d => by simpa using k d⟩

theorem congr (h : UpTo f₁ g) (e : ∀ d, f₂ d = f₁ d) : UpTo f₂ g := (funext e : f₂ = f₁) ▸ h

theorem zero (g : D → ℝ) : UpTo (fun _ => (0:E)) g := ⟨0,le_rfl,fun d => by simp⟩

theorem add (h : UpTo f₁ g) (k : UpTo f₂ g) : UpTo (fun d => f₁ d + f₂ d) g := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨B,hB,k⟩ := k
  exact ⟨C+B,add_nonneg hC hB,fun d => (norm_add_le _ _).trans (by
    rw [add_mul]
    exact add_le_add (h d) (k d))⟩

theorem neg (h : UpTo f g) : UpTo (fun d => -f d) g := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun d => (norm_neg _).trans_le (h d)⟩

theorem sub (h : UpTo f₁ g) (k : UpTo f₂ g) : UpTo (fun d => f₁ d - f₂ d) g :=
  (h.add k.neg).congr fun _ => sub_eq_add_neg _ _

theorem smul [NormedSpace ℝ E] (c : ℝ) (h : UpTo f g) : UpTo (fun d => c • f d) g := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨|c| * C,mul_nonneg (abs_nonneg c) hC,fun d => by
    rw [norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h d) (abs_nonneg c)⟩

theorem mul {A : Type*} [NormedRing A] {f₁ f₂ : D → A} (h : UpTo f₁ g₁) (k : UpTo f₂ g₂) :
    UpTo (fun d => f₁ d * f₂ d) (fun d => g₁ d * g₂ d) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨B,hB,k⟩ := k
  exact ⟨C*B,mul_nonneg hC hB,fun d => (norm_mul_le _ _).trans ((mul_le_mul (h d) (k d)
    (norm_nonneg _) ((norm_nonneg _).trans (h d))).trans_eq (mul_mul_mul_comm _ _ _ _))⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → D → E}
    (h : ∀ i ∈ s, UpTo (f i) g) : UpTo (fun d => ∑ i ∈ s, f i d) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero g
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem mean {ι : Type*} [NormedSpace ℝ E] [Module ℚ≥0 E] (s : Finset ι) {f : ι → D → E}
    (h : ∀ i ∈ s, UpTo (f i) g) : UpTo (fun d => 𝔼 i ∈ s, f i d) g :=
  ((sum s h).smul (s.card : ℝ)⁻¹).congr fun d => by
    rw [Finset.expect,← NNRat.cast_smul_eq_nnqsmul ℝ]
    simp

end UpTo

end Theory.WilsonUpTo
