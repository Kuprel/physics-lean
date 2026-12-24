import math.WilsonSlackB
import math.WilsonSlackC

/-!
# Fat lines are nearly constant along the axis

The line of level j in the slice x_a = 0 and the line in the slice x_a = s, carried back by the
poles, differ by C q √s times the difference for s = 1 (`Limit.cord_climb`). The same holds for the
paths which connect the centres of neighbouring blocks, where the pole at the first end has the
level j+1 (`Limit.slack_climb`). The mean of the second differences over all paths of a block is of
the second order (`Limit.slack_mean`), since it is zero to the first order for s = 1 and nearly
additive in s.

The definitions of the paths and their loops (`trail`, `slack`) are in WilsonSlackA.
-/

set_option autoImplicit false

namespace Theory.WilsonSlack
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField
open Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonFat
open Theory.WilsonSlackA Theory.WilsonSlackB Theory.WilsonSlackC
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

/-- **Lines at a distance s.** The constant depends only on the size of the matrices. -/
theorem _root_.Theory.WilsonVacuum.Limit.cord_climb (N : Type) [Fintype N] [DecidableEq N]
    [Nonempty N] : ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {R : Colour G N} {ν : Measure G}
    [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)},
    Limit R ν β P → ∀ {a c : Axis}, c ≠ a → ∀ {m j q : ℕ}, 2 ≤ q → ∀ {δ : ℝ},
    Small P (4*q) (fun x => (cord (others a) m j (field R x) 0 c : Matrix N N ℂ) -
      (pole a m j (field R x) 0 * cord (others a) m j (field R x) (unit a) c *
        (pole a m j (field R x) (wide m ^ j • unit c))⁻¹ : Uni N)) δ →
    ∀ (s : ℤ) (X : Axis → ℤ),
      Small P q (fun x => (cord (others a) m j (field R x) X c : Matrix N N ℂ) -
        (poles a m j (field R x) X s * cord (others a) m j (field R x) (X + s • unit a) c *
          (poles a m j (field R x) (X + wide m ^ j • unit c) s)⁻¹ : Uni N))
        (C * q * √|(s:ℝ)| * δ) := by
  obtain ⟨C,C0,key⟩ := climb N
  refine ⟨C,C0,?_⟩
  intro G _ _ _ _ _ _ _ _ R ν _ _ β P h a c hc m j q hq δ small s X
  exact key h (cord_flat (m := m) (j := j) hc) (i := j) (j := j) (Z := wide m ^ j • unit c)
    (by simp [unit_axis,hc]) hq (small.of_eq fun x => gap_one _ _) s X

/-- **Paths at a distance s.** Here the constant may depend on m and on the dimension. -/
theorem _root_.Theory.WilsonVacuum.Limit.slack_climb (N : Type) [Fintype N] [DecidableEq N]
    [Nonempty N] (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {R : Colour G N} {ν : Measure G}
    [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)},
    Limit R ν β P → ∀ {a : Axis} {j q : ℕ}, 2 ≤ q → ∀ {δ : ℝ},
    (∀ c, c ≠ a → Small P (4*q) (fun x => (cord (others a) m j (field R x) 0 c : Matrix N N ℂ) -
      (pole a m j (field R x) 0 * cord (others a) m j (field R x) (unit a) c *
        (pole a m j (field R x) (wide m ^ j • unit c))⁻¹ : Uni N)) δ) →
    ∀ (s : ℤ) (X : Axis → ℤ), ∀ b ∈ brick (others a) m,
      Small P q (fun x => (slack a m j (field R x) X b s : Matrix N N ℂ) - 1)
        (C * q * √|(s:ℝ)| * δ) := by
  obtain ⟨C,C0,key⟩ := climb N
  refine ⟨C * (2 * ((Extra.D+3 : ℕ) * m) + 1),by positivity,?_⟩
  intro G _ _ _ _ _ _ _ _ R ν _ _ β P h a j q hq δ small s X b hb
  have := h.prob
  obtain ⟨c0,hc0⟩ := exists_ne a
  have δ0 := (small c0 hc0).nonneg
  have t := trail_step h (by omega) (fun c hc => (small c hc).of_eq fun x => gap_one _ _) hb
  have k := key h (trail_flat hb) (i := j+1) (j := j) (Z := wide m ^ j • b)
    (by simp [brick_flat hb]) hq t s X
  refine (k.mono ?_).of_norm_le ((WilsonField.cont_int P ((continuous_subtype_val.comp
    ((slack_cont a m j X b s).comp (field_cont R))).sub continuous_const)).aestronglyMeasurable)
      fun x => ?_
  · have r : 0 ≤ C * q * √|(s:ℝ)| := by positivity
    calc C * q * √|(s:ℝ)| * (2 * ((Extra.D+3 : ℕ) * (m * δ)))
        ≤ C * q * √|(s:ℝ)| * (2 * ((Extra.D+3 : ℕ) * (m * δ)) + δ) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right δ0) r
      _ = _ := by ring
  · exact (norm_swap_one _ _ _ _).le

/-- **The mean over all paths of a block.** -/
theorem _root_.Theory.WilsonVacuum.Limit.slack_mean {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [Nonempty N] {R : Colour G N} {ν : Measure G}
    [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)} (h : Limit R ν β P)
    {a : Axis} {m j k L : ℕ} (hk : 1 ≤ k) {A : ℝ}
    (hA : ∀ s : ℕ, s ≤ L → ∀ b ∈ brick (others a) m,
      Small P (4*k) (fun x => (slack a m j (field R x) 0 b s : Matrix N N ℂ) - 1) (A * √s))
    (s : ℕ) (hs : s ≤ L) (X : Axis → ℤ) :
    Small P (2*k) (fun x => 𝔼 b ∈ brick (others a) m,
      ((slack a m j (field R x) X b s : Matrix N N ℂ) - 1)) (100 * k * A^2 * s) := by
  have := h.prob
  have all (t : ℕ) (ht : t ≤ L) (Y : Axis → ℤ) (b : Axis → ℤ) (hb : b ∈ brick (others a) m) :
      Small P (2*(2*k)) (fun x => (slack a m j (field R x) Y b t : Matrix N N ℂ) - 1) (A * √t) := by
    have e : 4*k = 2*(2*k) := by ring
    have s := (hA t ht b hb).comp (h.translate Y)
    rw [e] at s
    refine s.of_eq fun x => ?_
    rw [field_shift,slack_shift,zero_add]
  refine (mean_small h hk all s s s.lt_two_pow_self hs X).mono ?_
  have z : 0 ≤ k * A^2 * s := by positivity
  linarith only [z]

end
end Theory.WilsonSlack
