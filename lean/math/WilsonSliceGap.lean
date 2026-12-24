import math.WilsonSquareSize

/-!
# Lines and paths in slices at a distance

The one-step bound (`Slips`) gives bounds for the lines in two slices at the distance s
(`slips_drag`), for the paths in a block (`slips_slack`) and for the mean over all paths of a block
(`slips_mean`).
-/

set_option autoImplicit false

namespace Theory.WilsonSquares
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField Theory.WilsonMesh
open Theory.WilsonFat Theory.WilsonKnit Theory.WilsonSlack Theory.WilsonSlip
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  [MeasurableSpace G]

/-- The one-step bound at the level J with the constant C. -/
def Slips (R : Colour G N) (P : Measure (Cell → G)) (m κ : ℕ) (C ε x : ℝ) (J : ℕ) : Prop :=
  ∀ a c : Axis, c ≠ a → ∀ k : ℕ, 1 ≤ k → (k:ℝ)^κ * (x * (2*m+1)^J) ≤ 4^κ * ε →
    Small P (2*k) (hitch R a c m J) (C * (k^2*√x))

end

variable [Extra] (N : Type) [Fintype N] [DecidableEq N] [Nonempty N]

/-- **Lines at the distance s.** -/
theorem slips_drag : ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}, Limit R ν β P →
    ∀ {m κ J : ℕ} {C₁ ε x : ℝ}, Slips R P m κ C₁ ε x J → ∀ {a c : Axis}, c ≠ a → ∀ {k : ℕ}, 1 ≤ k →
    (k:ℝ)^κ * (x * (2*m+1)^J) ≤ ε → ∀ s : ℤ,
    Small P (2*k) (fun x => drag a c m J (field R x) 0 s) (C * C₁ * (k^3 * (√|(s:ℝ)| * √x))) := by
  obtain ⟨C,C0,climb⟩ := Limit.cord_climb N
  refine ⟨32*C,by positivity,?_⟩
  intro G _ _ _ _ _ _ _ _ R ν _ _ β P h m κ J C₁ ε x slips a c hc k hk fit s
  have f : ((4*k : ℕ) : ℝ)^κ * (x * (2*m+1)^J) ≤ 4^κ * ε := by
    push_cast
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left fit (by positivity)
  have one := slips a c hc (4*k) (by omega) f
  rw [show 2*(4*k) = 4*(2*k) by ring] at one
  refine ((climb h hc (by omega : 2 ≤ 2*k) one s 0).norm.mono (le_of_eq ?_)).of_eq fun x => ?_
  · push_cast
    ring
  · simp only [drag,zero_add]

/-- **Paths at the distance s.** -/
theorem slips_slack (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}, Limit R ν β P →
    ∀ {κ J : ℕ} {C₁ ε x : ℝ}, Slips R P m κ C₁ ε x J → ∀ {a : Axis} {k : ℕ}, 1 ≤ k →
    (8*k:ℝ)^κ * (x * (2*m+1)^J) ≤ 4^κ * ε → ∀ s : ℤ, ∀ b ∈ brick (others a) m,
    Small P (4*k) (fun x => (slack a m J (field R x) 0 b s : Matrix N N ℂ) - 1)
      (C * C₁ * (k^3*√x) * √|(s:ℝ)|) := by
  obtain ⟨C,C0,climb⟩ := Limit.slack_climb N m
  refine ⟨256*C,by positivity,?_⟩
  intro G _ _ _ _ _ _ _ _ R ν _ _ β P h κ J C₁ ε x slips a k hk fit s b hb
  have one (c : Axis) (hc : c ≠ a) := slips a c hc (8*k) (by omega) (by exact_mod_cast fit)
  simp only [show 2*(8*k) = 4*(4*k) by ring] at one
  refine (climb h (by omega : 2 ≤ 4*k) one s 0 b hb).mono (le_of_eq ?_)
  push_cast
  ring

/-- **The mean over all paths of a block.** -/
theorem slips_mean (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}, Limit R ν β P →
    ∀ {κ J : ℕ} {C₁ ε x : ℝ}, Slips R P m κ C₁ ε x J → 0 ≤ x → ∀ {a : Axis} {k : ℕ}, 1 ≤ k →
    (8*k:ℝ)^κ * (x * (2*m+1)^J) ≤ 4^κ * ε → ∀ n : ℕ,
    Small P (2*k) (fun x => 𝔼 b ∈ brick (others a) m,
      ((slack a m J (field R x) 0 b n : Matrix N N ℂ) - 1)) (C * C₁^2 * (k^7 * (x * n))) := by
  obtain ⟨C,C0,far⟩ := slips_slack N m
  refine ⟨100*C^2,by positivity,?_⟩
  intro G _ _ _ _ _ _ _ _ R ν _ _ β P h κ J C₁ ε x slips x0 a k hk fit n
  refine (h.slack_mean hk (L := n) (A := C*C₁*(k^3*√x)) (fun s _ b hb => ?_) n le_rfl 0).mono
    (le_of_eq ?_)
  · have := far h slips hk fit s b hb
    rwa [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg s)] at this
  · have q : √x^2 = x := Real.sq_sqrt x0
    calc 100*k*(C*C₁*(k^3*√x))^2*n = 100*C^2*C₁^2*(k^7*(√x^2*n)) := by ring
      _ = _ := by rw [q]

end
end Theory.WilsonSquares
