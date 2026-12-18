import math.PureRandomAccess

/-!
# Uniform words, general finite decoders and a two-bit one-qubit code
-/
namespace Theory.RandomAccess
open Matrix Holevo Real Finset
open scoped ComplexOrder
noncomputable section

variable {Y N : Type} [Fintype Y] [Fintype N] [DecidableEq N] {m n : ℕ}

/-- The uniform measure used by `bitError` is the product of the fair-bit laws. -/
theorem fair (x : Word n) :
    Fano.uniform (Word n) x = ∏ i : Fin n, Fano.uniform Bool (x i) := by
  simp [Fano.uniform,Word]

def yes (E : Y → Matrix N N ℂ) (answer : Y → Bool) :=
  ∑ y ∈ univ.filter (fun y => answer y = true), E y

omit [Fintype N] in
theorem no (E : Y → Matrix N N ℂ) (answer : Y → Bool) (h : ∑ y, E y = 1) :
    1 - yes E answer = ∑ y ∈ univ.filter (fun y => answer y ≠ true), E y := by
  unfold yes
  rw [sub_eq_iff_eq_add',sum_filter_add_sum_filter_not,h]

omit [Fintype N] in
theorem effect (E : Y → Matrix N N ℂ) (answer : Y → Bool)
    (hp : ∀ y, (E y).PosSemidef) (h : ∑ y, E y = 1) : Test (yes E answer) := by
  refine ⟨posSemidef_sum _ (fun y _ => hp y),?_⟩
  rw [no E answer h]
  exact posSemidef_sum _ (fun y _ => hp y)

theorem decoded_miss (ρ : Matrix N N ℂ) (E : Y → Matrix N N ℂ) (answer : Y → Bool)
    (h : ∑ y, E y = 1) (b : Bool) :
    miss ρ (yes E answer) b =
      ∑ y ∈ univ.filter (fun y => answer y ≠ b), readout E ρ y := by
  have e : wrong (yes E answer) b = ∑ y ∈ univ.filter (fun y => answer y ≠ b), E y := by
    cases b
    · simp [wrong,yes]
    · exact no E answer h
  rw [miss,e,Matrix.mul_sum,trace_sum,Complex.re_sum]
  rfl

/-- A decoder may use a different finite measurement and answer function for each bit. -/
theorem finite_decoders (R : Word n → Matrix (Word m) (Word m) ℂ) (hr : ∀ x, State (R x))
    {O : Fin n → Type} [∀ i, Fintype (O i)]
    (E : ∀ i, O i → Matrix (Word m) (Word m) ℂ) (answer : ∀ i, O i → Bool)
    (hp : ∀ i y, (E i y).PosSemidef) (h : ∀ i, ∑ y, E i y = 1)
    {ε : ℝ} (herr : ∀ i, mean (fun x : Word n =>
      ∑ y ∈ univ.filter (fun y => answer i y ≠ x i), readout (E i) (R x) y) ≤ ε)
    (half : ε ≤ 1/2) : n * (1 - binEntropy ε / log 2) ≤ (m : ℝ) := by
  apply nayak R hr (fun i => yes (E i) (answer i)) (fun i => effect _ _ (hp i) (h i)) _ half
  intro i
  simp only [bitError,decoded_miss _ _ _ (h i)]
  exact herr i

def encoder (x : Word 2) := twoInOne (x 0) (x 1)

def tests : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![Qubit.ρ 1 0 0,Qubit.ρ 0 0 1]

theorem one_qubit :
    (∀ x, State (encoder x)) ∧ (∀ i, Test (tests i)) ∧
    (∀ x i, 1 - miss (encoder x) (tests i) (x i) = (1+1/√2)/2) ∧
    (∀ i, 1 - bitError encoder (tests i) i = (1+1/√2)/2) := by
  have e (x : Word 2) (i : Fin 2) :
      1 - miss (encoder x) (tests i) (x i) = (1+1/√2)/2 := by
    obtain ⟨_,_,_,a,b⟩ := square_code (x 0) (x 1)
    fin_cases i
    · exact a
    · exact b
  refine ⟨fun _ => (square_code _ _).1,?_,e,?_⟩
  · intro i
    fin_cases i
    · exact (square_code false false).2.1
    · exact (square_code false false).2.2.1
  · intro i
    have h (x : Word 2) : miss (encoder x) (tests i) (x i) = 1 - (1+1/√2)/2 := by
      linarith only [e x i]
    simp only [bitError,h,mean_const,sub_sub_cancel]


end
end Theory.RandomAccess
