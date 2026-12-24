import math.WilsonLevel
/-!
# Bounds up to a constant for matrices of all sizes

Let f and o be functions on the same set of data d. The values of f are matrices, whose size may depend on d, and o is a
bound for each level n. `Under f o` says that the norm of level n of f d is at most C o(d,n), with a constant C which does
not depend on d, on n or on the size of the matrices. A product costs one level: its bound is `twin o o'`, the function
o(d,n+1) o'(d,n+1).
-/

set_option autoImplicit false

namespace Theory.WilsonUnder
open Finset Theory.TraceMatrix Theory.WilsonLevel
open scoped Matrix BigOperators

variable {D : Type*} {N : D → Type} [∀ d, Fintype (N d)]

/-- The norm of level n of f is at most a constant times o, for all n. -/
def Under (f : ∀ d, Matrix (N d) (N d) ℂ) (o : D → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ d n, level n (f d) ≤ C * o d n

/-- The bound for a product. -/
def twin (o o' : D → ℕ → ℝ) (d : D) (n : ℕ) : ℝ := o d (n+1) * o' d (n+1)

namespace Under
variable {f g : ∀ d, Matrix (N d) (N d) ℂ} {o o' : D → ℕ → ℝ}

theorem of_le (h : ∀ d n, level n (f d) ≤ o d n) : Under f o := ⟨1,zero_le_one,fun d n => by simpa using h d n⟩

theorem trans (h : Under f o) (k : ∃ C : ℝ, 0 ≤ C ∧ ∀ d n, o d n ≤ C * o' d n) : Under f o' := by
  obtain ⟨A,A0,a⟩ := h
  obtain ⟨B,B0,b⟩ := k
  exact ⟨A*B,mul_nonneg A0 B0,fun d n => (a d n).trans
    ((mul_le_mul_of_nonneg_left (b d n) A0).trans_eq (mul_assoc _ _ _).symm)⟩

theorem mono (h : Under f o) (k : ∀ d n, o d n ≤ o' d n) : Under f o' :=
  h.trans ⟨1,zero_le_one,fun d n => by simpa using k d n⟩

theorem congr (h : Under f o) (e : ∀ d, g d = f d) : Under g o := (funext e : g = f) ▸ h

variable [∀ d, DecidableEq (N d)] [∀ d, Nonempty (N d)]

theorem zero (o : D → ℕ → ℝ) : Under (fun d => (0 : Matrix (N d) (N d) ℂ)) o :=
  ⟨0,le_rfl,fun d n => by rw [level_zero,zero_mul]⟩

theorem add (h : Under f o) (k : Under g o) : Under (fun d => f d + g d) o := by
  obtain ⟨A,A0,a⟩ := h
  obtain ⟨B,B0,b⟩ := k
  refine ⟨A+B,add_nonneg A0 B0,fun d n => (level_add n _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (a d n) (b d n)

theorem neg (h : Under f o) : Under (fun d => -f d) o := by
  obtain ⟨A,A0,a⟩ := h
  exact ⟨A,A0,fun d n => by rw [level_neg]; exact a d n⟩

theorem sub (h : Under f o) (k : Under g o) : Under (fun d => f d - g d) o :=
  (h.add k.neg).congr fun _ => sub_eq_add_neg _ _

theorem star (h : Under f o) : Under (fun d => (f d)ᴴ) o := by
  obtain ⟨A,A0,a⟩ := h
  exact ⟨A,A0,fun d n => by rw [level_star]; exact a d n⟩

theorem smul (c : ℝ) (h : Under f o) : Under (fun d => c • f d) o := by
  obtain ⟨A,A0,a⟩ := h
  refine ⟨|c| * A,mul_nonneg (abs_nonneg c) A0,fun d n => (level_smul n _ c).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (a d n) (abs_nonneg c)

/-- **Products cost one level.** -/
theorem mul (h : Under f o) (k : Under g o') : Under (fun d => f d * g d) (twin o o') := by
  obtain ⟨A,A0,a⟩ := h
  obtain ⟨B,B0,b⟩ := k
  refine ⟨A*B,mul_nonneg A0 B0,fun d n => (level_mul_le _ _ (a d (n+1)) (b d (n+1))).trans_eq ?_⟩
  unfold twin
  ring

/-- Factors with a bounded operator norm cost nothing. -/
theorem top_mul (h : Under f o) {K : ℝ} (hK : ∀ d, top (g d) ≤ K) : Under (fun d => g d * f d) o := by
  obtain ⟨A,A0,a⟩ := h
  refine ⟨|K| * A,mul_nonneg (abs_nonneg K) A0,fun d n => ?_⟩
  refine (level_top_mul n _ _ ((hK d).trans (le_abs_self K))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (a d n) (abs_nonneg K)

theorem mul_top (h : Under f o) {K : ℝ} (hK : ∀ d, top (g d) ≤ K) : Under (fun d => f d * g d) o := by
  obtain ⟨A,A0,a⟩ := h
  refine ⟨A * |K|,mul_nonneg A0 (abs_nonneg K),fun d n => ?_⟩
  refine (level_mul_top n _ _ ((hK d).trans (le_abs_self K))).trans ?_
  calc level n (f d) * |K| ≤ A * o d n * |K| := mul_le_mul_of_nonneg_right (a d n) (abs_nonneg K)
    _ = A * |K| * o d n := by ring

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ∀ d, Matrix (N d) (N d) ℂ} (h : ∀ i ∈ s, Under (f i) o) :
    Under (fun d => ∑ i ∈ s, f i d) o := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (zero o).congr fun d => sum_empty
  | insert i s hi ih =>
    exact ((h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))).congr
      fun d => sum_insert hi

theorem mean {ι : Type*} (s : Finset ι) {f : ι → ∀ d, Matrix (N d) (N d) ℂ} (h : ∀ i ∈ s, Under (f i) o) :
    Under (fun d => 𝔼 i ∈ s, f i d) o :=
  ((sum s h).smul ((s.card : ℝ)⁻¹)).congr fun d => by
    rw [expect,← NNRat.cast_smul_eq_nnqsmul ℝ]
    simp

end Under
end Theory.WilsonUnder
