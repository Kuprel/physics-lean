import math.WilsonTwistLevel
import math.WilsonBeak

/-!
# The inputs of the step to the next level

The path `beak` is close to the line of level j (`beak_level`). In the sum over the 2m+1 lines of a block
the reflection gains a factor 1 - 1/(8k), up to terms of a higher order (`fold_level`). These are the
inputs of the step from the level j to the level j+1 in `WilsonTwistClimb`.
-/

set_option autoImplicit false

namespace Theory.WilsonSquares
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField Theory.WilsonMesh
open Theory.WilsonFat Theory.WilsonKnit Theory.WilsonSlack Theory.WilsonTwist Theory.WilsonBend
open Theory.WilsonFoldChain Theory.WilsonBeak
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N}
  {P : Measure (Cell → G)} {m κ j : ℕ} {S M ε x : ℝ}

/-- The bounds for the paths in the blocks of the level j. -/
def Slacks (R : Colour G N) (P : Measure (Cell → G)) (m κ : ℕ) (S ε x : ℝ) (j : ℕ) : Prop :=
  ∀ (a : Axis) (k : ℕ), 1 ≤ k → (8*k:ℝ)^κ * (x * (2*m+1)^j) ≤ 4^κ * ε → ∀ s : ℤ,
    ∀ b ∈ brick (others a) m, Small P (4*k) (fun y => (slack a m j (field R y) 0 b s : Matrix N N ℂ) - 1)
      (S * (k^3*√x) * √|(s:ℝ)|)

/-- The bounds for the mean over the paths in the blocks of the level j. -/
def Means (R : Colour G N) (P : Measure (Cell → G)) (m κ : ℕ) (M ε x : ℝ) (j : ℕ) : Prop :=
  ∀ (a : Axis) (k : ℕ), 1 ≤ k → (8*k:ℝ)^κ * (x * (2*m+1)^j) ≤ 4^κ * ε → ∀ n : ℕ,
    Small P (2*k) (fun y => 𝔼 b ∈ brick (others a) m,
      ((slack a m j (field R y) 0 b n : Matrix N N ℂ) - 1)) (M * (k^7 * (x * n)))

end

theorem wide_cast (m n : ℕ) : (((2*m+1)^n : ℕ) : ℤ) = wide m ^ n := by
  unfold wide
  push_cast
  ring

theorem wide_real (m n : ℕ) : ((wide m ^ n : ℤ) : ℝ) = (2*m+1)^n := by
  unfold wide
  push_cast
  ring

/-- The difference of a path of the fattest lines and the symmetric line. -/
theorem beak_level [Extra] (m : ℕ) {U : ℝ} (hU : 0 ≤ U) : ∃ C : ℝ, 0 < C ∧ ∀ {N : Type} [Fintype N]
    [DecidableEq N] [Nonempty N] {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}, Limit R ν β P →
    ∀ {κ j : ℕ} {D ε x : ℝ}, 10 ≤ κ → 0 ≤ x → 4 ≤ (2*m+1:ℝ) → 0 ≤ D → D*√ε ≤ 1 →
    (∀ i < j, Dragged R P m κ U ε x i) → (∀ i < j, Turned R P m κ D ε x i) → ∀ {k : ℕ}, 1 ≤ k →
    (k:ℝ)^κ * (x * (2*m+1)^j) ≤ ε → ∀ (c : Axis),
    Small P (2*k) (fun y => (beak univ m c j (field R y) 0 : Matrix N N ℂ) -
      (hub m j c (field R y) 0 : Matrix N N ℂ)) (C * (k^3 * √(x * (2*m+1)^j))) := by
  obtain ⟨C,C0,key⟩ := Limit.beak_small m
  refine ⟨C*(3*U+4),by positivity,?_⟩
  intro N _ _ _ G _ _ _ _ _ _ _ _ R ν _ _ β P h κ j D ε x hκ x0 hB D0 hD d t k hk fit c
  have B1 : (1:ℝ) ≤ 2*m+1 := by linarith only [hB]
  have B0 : (0:ℝ) ≤ 2*m+1 := by linarith only [hB]
  have a := key h (mem_univ c) (j := j) (q := 2*k) (by omega)
    (δ := fun i => (3*U+4) * (k^3 * √(x * (2*m+1)^i))) (fun i hi c _ c' _ =>
      hub_level h hκ x0 D0 hD (d i hi) (t i hi) hk (by
        have : (2*m+1:ℝ)^i ≤ (2*m+1)^j := pow_le_pow_right₀ B1 hi.le
        exact (by gcongr : (k:ℝ)^κ * (x * (2*m+1)^i) ≤ k^κ * (x * (2*m+1)^j)).trans fit) 0 c c') 0
  refine a.mono ?_
  rw [← mul_sum,← mul_sum]
  have r := mul_le_mul_of_nonneg_left (root_sum (x := x) hB j) (by positivity : 0 ≤ C*(3*U+4)*(k:ℝ)^3)
  linarith only [r]

/-- **The sum over a block.** The reflection gains the factor 1 - 1/(8k). -/
theorem fold_level [Extra] (m : ℕ) (hm : 3 ≤ m) {U : ℝ} (hU : 0 ≤ U) : ∃ C : ℝ, 0 < C ∧
    ∀ {N : Type} [Fintype N] [DecidableEq N] [Nonempty N] {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}, Limit R ν β P →
    ∀ {κ j : ℕ} {D ε x : ℝ}, 10 ≤ κ → 0 ≤ x → 0 ≤ D → D*√ε ≤ 1 →
    (∀ i < j, Dragged R P m κ U ε x i) → (∀ i ≤ j, Turned R P m κ D ε x i) → ∀ {k : ℕ}, 1 ≤ k →
    (k:ℝ)^κ * (x * (2*m+1)^j) ≤ ε → (2*k:ℝ)^κ * (x * (2*m+1)^j) ≤ ε → ∀ (a c : Axis) (X : Axis → ℤ),
    Small P (2*k) (fun y => ∑ i ∈ range (2*m+1),
      (relay (hub m j c) c (wide m ^ j) (field R y) X i : Matrix N N ℂ) *
        ((twist a m j c (field R y) (X + ((i:ℤ) * wide m ^ j) • unit c) : Matrix N N ℂ) -
          (hub m j c (field R y) (X + ((i:ℤ) * wide m ^ j) • unit c) : Matrix N N ℂ)) *
        (relay (hub m j c) c (wide m ^ j) (field R y) X (i+1) : Matrix N N ℂ)ᴴ)
      ((2*m+1) * (1 - 1/(8*k)) * (D * (k^8 * (x * (2*m+1)^j))) + 8*(2*m+1) *
        (C * (k^3 * √(x * (2*m+1)^j)) * (D * ((2*k)^8 * (x * (2*m+1)^j))) +
          (D * ((2*k)^8 * (x * (2*m+1)^j)))^2)) := by
  obtain ⟨C,C0,beaks⟩ := beak_level m hU
  refine ⟨8*C,by positivity,?_⟩
  intro N _ _ _ G _ _ _ _ _ _ _ _ R ν _ _ β P h κ j D ε x hκ x0 D0 hD d t k hk fit fit2 a c X
  have hB : (4:ℝ) ≤ 2*m+1 := by
    have : (3:ℝ) ≤ m := by exact_mod_cast hm
    linarith only [this]
  have f2 : ((2*k : ℕ) : ℝ)^κ * (x * (2*m+1)^j) ≤ ε := by exact_mod_cast fit2
  have q : 2*(2*k) = 4*k := by ring
  have h1 := skew_matrix h (t j le_rfl a c k hk fit)
  have h2 := skew_matrix h (t j le_rfl a c (2*k) (by omega) f2)
  have h3 := beaks h hκ x0 hB D0 hD d (fun i hi => t i hi.le) (by omega : 1 ≤ 2*k) f2 c
  rw [q] at h2 h3
  refine (h.fold_chain (span_nonneg m j) (by have := span_eq m j; omega) (twist_beam a m j c)
    (hub_beam m j c) (beak_cone univ m c j) hm hk h1 h2 h3 X).mono (le_of_eq ?_)
  push_cast
  ring

end
end Theory.WilsonSquares
