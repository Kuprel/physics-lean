import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic

/-! Explicit finite sampling laws, written as expectations of test functions.
All branches are binary. No concentration theorem or independence axiom is assumed. -/
noncomputable section
namespace Theory.BinarySampling

variable {J : Type*}

def Near (x y : J → ℝ) (d : ℝ) := ∀ j, |x j - y j| ≤ d

/-- Expectation of f of the sum of n independent signs of mean u. -/
def signs (u : ℝ) : ℕ → (ℝ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => ((1+u)/2) * signs u n (fun t => f (t+1)) +
              ((1-u)/2) * signs u n (fun t => f (t-1))

def average (u : ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ := signs u n (fun t => f (t / n))

variable {u c t : ℝ} {n : ℕ}

theorem signs_mono (hu : |u| ≤ 1) {f g : ℝ → ℝ} (h : ∀ z, f z ≤ g z) :
    signs u n f ≤ signs u n g := by
  rw [abs_le] at hu
  induction n generalizing f g with
  | zero => exact h 0
  | succ n ih =>
    rw [signs, signs]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih fun z => h (z+1)) (by linarith))
      (mul_le_mul_of_nonneg_left (ih fun z => h (z-1)) (by linarith))

@[simp] theorem signs_const (u c : ℝ) (n : ℕ) : signs u n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [signs, ih]; ring

theorem signs_quadratic (u a b c : ℝ) (n : ℕ) :
    signs u n (fun z => c + a * (z - n*u + b)^2) = c + a * (n*(1-u^2) + b^2) := by
  induction n generalizing b with
  | zero => simp [signs]
  | succ n ih =>
    rw [signs, Nat.cast_succ]
    have hp : ∀ z : ℝ, z+1 - (n+1)*u + b = z - n*u + (b+1-u) := by intro; ring
    have hm : ∀ z : ℝ, z-1 - (n+1)*u + b = z - n*u + (b-1-u) := by intro; ring
    simp_rw [hp, hm, ih]
    ring

theorem average_bound (hu : |u| ≤ 1) (f : ℝ → ℝ) (h : ∀ z, f z ≤ c) :
    average u n f ≤ c := by
  exact (signs_mono (n := n) (f := fun z => f (z/n)) (g := fun _ => c) hu
    (fun z => h _)).trans_eq (signs_const _ _ _)

/-- Chebyshev estimate with a continuation of risk at most c on the good event. -/
theorem average_risk (hu : |u| ≤ 1) (hn : 0 < n) (ht : 0 < t) (hc : 0 ≤ c)
    (f : ℝ → ℝ) (h1 : ∀ z, f z ≤ 1) (hgood : ∀ z, |u-z| ≤ t → f z ≤ c) :
    average u n f ≤ c + 1 / (n * t^2) := by
  let a : ℝ := 1 / ((n : ℝ)^2 * t^2)
  have ha : 0 < a := by unfold a; positivity
  unfold average
  refine (signs_mono (g := fun z => c + a * (z - n*u + 0)^2) hu ?_).trans ?_
  · intro z
    by_cases h : |u - z / (n : ℝ)| ≤ t
    · exact (hgood _ h).trans (le_add_of_nonneg_right (by positivity))
    · have hs : t^2 ≤ (u - z / (n : ℝ))^2 := by
        simpa using pow_le_pow_left₀ ht.le (not_le.mp h).le 2
      have hh : 1 ≤ a * (z - n*u + 0)^2 := by
        unfold a
        rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
        field_simp at hs
        nlinarith
      exact (h1 _).trans (by linarith)
  · rw [signs_quadratic]
    apply add_le_add_right
    calc
      _ ≤ a * n := by
        apply mul_le_mul_of_nonneg_left _ ha.le
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg u)]
      _ = _ := by unfold a; field_simp

end Theory.BinarySampling
end

/-! Sampling all labels with the estimate held fixed within a stage. -/
noncomputable section
namespace Theory.BinarySampling

variable {J : Type} [DecidableEq J] {u : J → ℝ} {t c : ℝ} {n : ℕ}

/-- One independent average per label, followed by the continuation f. -/
def batch (u : J → ℝ) (n : ℕ) (f : (J → ℝ) → ℝ) : List J → (J → ℝ) → ℝ
  | [], z => f z
  | a::l, z => average (u a) n fun w => batch u n f l (Function.update z a w)

theorem batch_bound (hu : ∀ a, |u a| ≤ 1) (f : (J → ℝ) → ℝ)
    (hf : ∀ z, f z ≤ c) (l : List J) (z : J → ℝ) : batch u n f l z ≤ c := by
  induction l generalizing z with
  | nil => exact hf z
  | cons a l ih => exact average_bound (hu a) _ fun _ => ih _

theorem batch_risk (hu : ∀ a, |u a| ≤ 1) (hn : 0 < n) (ht : 0 < t) (hc : 0 ≤ c)
    (f : (J → ℝ) → ℝ) (h1 : ∀ z, f z ≤ 1)
    (hgood : ∀ z, Near u z t → f z ≤ c) (l : List J) (z : J → ℝ)
    (hz : ∀ a, a ∉ l → |u a - z a| ≤ t) :
    batch u n f l z ≤ c + l.length / (n * t^2) := by
  induction l generalizing z with
  | nil =>
    simp only [batch, List.length_nil, Nat.cast_zero, zero_div, add_zero]
    exact hgood z fun a => hz a (by simp)
  | cons a l ih =>
    rw [batch, List.length_cons, Nat.cast_succ, add_div, ← add_assoc]
    apply average_risk (hu a) hn ht (by positivity)
    · intro w
      exact batch_bound hu f h1 _ _
    · intro w hw
      apply ih
      intro i hi
      by_cases e : i = a
      · simpa [e] using hw
      · rw [Function.update_of_ne e]
        exact hz i (by simp [hi, e])

end Theory.BinarySampling
end
