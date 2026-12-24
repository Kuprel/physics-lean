import math.WilsonFineLine
import math.WilsonOneSide
import math.WilsonSlackC
/-!
# The mean over the paths of a block, with a constant which does not depend on the number of colours

If the paths in a block change by at most A √s over the distance s in the norm of level n+1, then the mean of the changes over
all paths of the block is of the second order: it is at most a constant times 2^n A² s in the norm of level n
(`Limit.mean_fine`).

For one step this is the linearisation of `mid` (`level_mean_one`). For two equal distances the mean is, up to terms of the
second order, the difference of a function on one side of a slice and its mirror image (`level_mean_double`), and
`Limit.fold_fine` gives a factor below 2 for it. An arbitrary distance is a sum of powers of two (`level_mean_add`).
-/

set_option autoImplicit false

namespace Theory.WilsonClimbMean
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonField Theory.WilsonMesh Theory.WilsonKnit Theory.WilsonFat Theory.WilsonSlack
open Theory.WilsonSlackC Theory.WilsonSize
open Theory.TraceMatrix hiding mean
open Theory.WilsonLevel Theory.WilsonFineLine
open scoped Matrix BigOperators
noncomputable section

/-! ## A single field -/

section
variable [Extra] {N : Type} [Fintype N] [DecidableEq N] [Nonempty N] {a : Axis} {m j : ℕ} {y : Cell → Uni N}
  {X : Axis → ℤ}

/-- One step: the mean is of the second order. -/
theorem level_mean_one (n : ℕ) : level n (mean a m j y X 1) ≤
    4 * (level (n+1) ((slack a m j y X 0 1 : Matrix N N ℂ) - 1)^2 +
      𝔼 b ∈ brick (others a) m, level (n+1) ((slack a m j y X b 1 : Matrix N N ℂ) - 1)^2) := by
  have k := level_mid_linear n (s := brick (others a) m) (o := 0) (u := fun b => slack a m j y X b 1) ⟨0,zero_brick⟩
  rw [WilsonSlackA.mid_slack,Submonoid.coe_one,sub_self,zero_sub,level_neg] at k
  exact k

/-- Two distances after each other. -/
theorem level_mean_add (n : ℕ) (s t : ℤ) : level n (mean a m j y X (s+t)) ≤ level n (mean a m j y X s) +
    level n (mean a m j y (X + s • unit a) t) + 𝔼 b ∈ brick (others a) m,
      level (n+1) ((slack a m j y X b s : Matrix N N ℂ) - 1) *
        level (n+1) ((slack a m j y (X + s • unit a) b t : Matrix N N ℂ) - 1) := by
  have k := congrArg (level n) (mean_add (a := a) (m := m) (j := j) (y := y) (X := X) s t)
  rw [level_mul_uni,level_uni_mul] at k
  rw [k]
  refine (level_add n _ _).trans (add_le_add ((level_add n _ _).trans_eq ?_) ?_)
  · rw [level_mul_uni,level_uni_mul]
  · refine (level_mean n _ _).trans (expect_le_expect fun b _ => ?_)
    refine (level_mul n _ _).trans_eq ?_
    rw [level_mul_uni,level_uni_mul]

theorem level_half (n r : ℕ) : level n (half a m j r y) = level n (mean a m j y 0 r) := by
  rw [half,level_mul_uni,level_uni_mul]

/-- **Two equal distances.** -/
theorem level_mean_double (n r : ℕ) : level n (mean a m j y (-((r:ℤ) • unit a)) (r+r)) ≤
    level n (half a m j r y - half a m j r (reflectAlong a y)) +
      𝔼 b ∈ brick (others a) m, level (n+1) ((slack a m j y (-((r:ℤ) • unit a)) b r : Matrix N N ℂ) - 1)^2 +
      𝔼 b ∈ brick (others a) m, level (n+1) ((slack a m j y (-((r:ℤ) • unit a)) b r : Matrix N N ℂ) - 1) *
        level (n+1) ((slack a m j y 0 b r : Matrix N N ℂ) - 1) := by
  let W : Axis → ℤ := -((r:ℤ) • unit a)
  have w : W + (r:ℤ) • unit a = 0 := neg_add_cancel _
  let E (b : Axis → ℤ) : Uni N := slack a m j y W b r
  let F (b : Axis → ℤ) : Uni N := slack a m j y 0 b r
  let V : Uni N := poles a m (j+1) y 0 r
  have k := mean_add (a := a) (m := m) (j := j) (y := y) (X := W) r r
  rw [w] at k
  have first : mean a m j y W r = -half a m j r (reflectAlong a y) +
      𝔼 b ∈ brick (others a) m, ((E b)⁻¹ : Uni N) *
        (((E b : Matrix N N ℂ) - 1) * ((E b : Matrix N N ℂ) - 1)) := by
    rw [half_reflect,← expect_neg_distrib,← expect_add_distrib]
    exact expect_congr rfl fun b _ => inv_order (E b)
  have all : (V : Matrix N N ℂ) * mean a m j y W (r+r) * (V⁻¹ : Uni N) =
      (half a m j r y - half a m j r (reflectAlong a y)) +
        (𝔼 b ∈ brick (others a) m, ((E b)⁻¹ : Uni N) *
          (((E b : Matrix N N ℂ) - 1) * ((E b : Matrix N N ℂ) - 1))) +
        𝔼 b ∈ brick (others a) m, ((E b : Matrix N N ℂ) - 1) *
          ((V : Matrix N N ℂ) * ((F b : Matrix N N ℂ) - 1) * (V⁻¹ : Uni N)) := by
    refine k.trans ?_
    rw [first]
    change _ + half a m j r y + _ = _
    abel
  have z := congrArg (level n) all
  rw [level_mul_uni,level_uni_mul] at z
  rw [z]
  refine (level_add n _ _).trans (add_le_add ((level_add n _ _).trans (add_le_add_right ?_ _)) ?_)
  · refine (level_mean n _ _).trans (expect_le_expect fun b _ => ?_)
    rw [level_uni_mul,pow_two]
    exact level_mul n _ _
  · refine (level_mean n _ _).trans (expect_le_expect fun b _ => ?_)
    refine (level_mul n _ _).trans_eq ?_
    rw [level_mul_uni,level_uni_mul]

end

/-! ## The size -/

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N] [DecidableEq N]
  [Nonempty N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
  {P : Measure (Cell → G)} {a : Axis} {m j n : ℕ} {X : Axis → ℤ}

/-- The paths of a block over the distance s. -/
abbrev paths (R : Colour G N) (a : Axis) (m j : ℕ) (X : Axis → ℤ) (b : Axis → ℤ) (s : ℕ) (y : Cell → G) : Matrix N N ℂ :=
  (slack a m j (field R y) X b s : Matrix N N ℂ) - 1

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Nonempty N] in
theorem mean_field_cont (X : Axis → ℤ) (s : ℤ) : Continuous fun y : Cell → G => mean a m j (field R y) X s :=
  (mean_cont a m j X s).comp (field_cont R)

omit [IsTopologicalGroup G] [T2Space G] in
/-- The bound for two distances after each other. -/
theorem add_fine [IsProbabilityMeasure P] {s t : ℕ} {A A' B B' : ℝ}
    (hs : ∀ b ∈ brick (others a) m, Fine P (n+1) (paths R a m j X b s) A)
    (ht : ∀ b ∈ brick (others a) m, Fine P (n+1) (paths R a m j (X + (s:ℤ) • unit a) b t) A')
    (ms : Fine P n (fun y => mean a m j (field R y) X s) B)
    (mt : Fine P n (fun y => mean a m j (field R y) (X + (s:ℤ) • unit a) t) B') :
    Fine P n (fun y => mean a m j (field R y) X (s+t)) (B + B' + A * A') := by
  have z := mul_nonneg (hs 0 zero_brick).nonneg (ht 0 zero_brick).nonneg
  exact Fine.of_small (mean_field_cont X _) ((ms.small.add (exponent_pos n) mt.small).add (exponent_pos n)
    (Small.expect (exponent_pos n) z fun b hb => (hs b hb).small.mul_level (ht b hb).small))
    fun y => level_mean_add n _ _

/-- The bound for two equal distances. -/
theorem double_fine (h : Limit R ν β P) {r : ℕ} {A B : ℝ}
    (hr : ∀ X, ∀ b ∈ brick (others a) m, Fine P (n+1) (paths R a m j X b r) A)
    (mr : Fine P n (fun y => mean a m j (field R y) 0 r) B) (X : Axis → ℤ) :
    Fine P n (fun y => mean a m j (field R y) X (r+r)) ((2 - 1/2^(n+1)) * B + 2 * A^2) := by
  have := h.prob
  let W : Axis → ℤ := -((r:ℤ) • unit a)
  have ch : Continuous fun y : Cell → G => half a m j r (field R y) := (half_cont a m j r).comp (field_cont R)
  have s1 : Fine P n (fun y => half a m j r (field R y)) B :=
    Fine.of_small ch mr.small fun y => (level_half n r).le
  have s2 := (h.fold_fine a (half_needs r) s1).small
  have s3 := Small.expect (exponent_pos n) (sq_nonneg A) fun b hb => (hr W b hb).small.sq_level
  have z := mul_nonneg (hr W 0 zero_brick).nonneg (hr 0 0 zero_brick).nonneg
  have s4 := Small.expect (exponent_pos n) z fun b hb => (hr W b hb).small.mul_level (hr 0 b hb).small
  have s : Fine P n (fun y => mean a m j (field R y) W (r+r)) ((2 - 1/2^(n+1)) * B + 2 * A^2) := by
    refine Fine.of_small (mean_field_cont W _) (((s2.add (exponent_pos n) s3).add (exponent_pos n) s4).mono
      (by linarith only)) fun y => ?_
    rw [field_reflect]
    exact level_mean_double n r
  refine (h.fine_move (F := fun y => mean a m j y W (r+r)) s (X - W)).of_eq fun y => ?_
  rw [mean_shift,add_sub_cancel]

omit [IsTopologicalGroup G] [T2Space G] in
/-- The bound for one step. -/
theorem one_fine [IsProbabilityMeasure P] {A : ℝ}
    (h1 : ∀ b ∈ brick (others a) m, Fine P (n+1) (paths R a m j X b 1) A) :
    Fine P n (fun y => mean a m j (field R y) X 1) (8 * A^2) := by
  have s := Small.expect (exponent_pos n) (sq_nonneg A) fun b hb => (h1 b hb).small.sq_level
  exact Fine.of_small (mean_field_cont X _) ((((h1 0 zero_brick).small.sq_level.add (exponent_pos n) s).const_mul
    (by norm_num : (0:ℝ) ≤ 4)).mono (by linarith only)) fun y => level_mean_one n

/-- The bound for the powers of two. -/
theorem power_fine (h : Limit R ν β P) {L : ℕ} {A : ℝ}
    (hA : ∀ s : ℕ, s ≤ L → ∀ X, ∀ b ∈ brick (others a) m, Fine P (n+1) (paths R a m j X b s) (A * √s)) (i : ℕ) :
    2^i ≤ L → ∀ X : Axis → ℤ, Fine P n (fun y => mean a m j (field R y) X (2^i : ℕ)) (8 * 2^n * A^2 * 2^i) := by
  have := h.prob
  have k1 : (1:ℝ) ≤ 2^n := one_le_pow₀ one_le_two
  have A2 := sq_nonneg A
  induction i with
  | zero =>
    intro hL X
    have s := one_fine (R := R) (X := X) (n := n) (A := A) fun b hb => by
      have s := hA 1 hL X b hb
      simpa only [Nat.cast_one,Real.sqrt_one,mul_one] using s
    refine s.mono ?_
    nlinarith only [mul_le_mul_of_nonneg_right k1 A2]
  | succ i ih =>
    intro hL X
    have e : 2^(i+1) = 2^i + 2^i := by ring
    have hi : 2^i ≤ L := by omega
    have s := double_fine h (hA _ hi) (ih hi 0) X
    rw [e,Nat.cast_add]
    refine s.mono ?_
    have r : (√((2^i : ℕ) : ℝ))^2 = 2^i := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast
      rfl
    have p : (2:ℝ)^n ≠ 0 := by positivity
    have q : (2 - 1/2^(n+1)) * (8 * 2^n * A^2 * 2^i) = 16 * 2^n * A^2 * 2^i - 4 * A^2 * 2^i := by
      rw [pow_succ]
      field_simp
      ring
    have z : 0 ≤ A^2 * 2^i := by positivity
    rw [q,mul_pow,r,show (2:ℝ)^(i+1) = 2^i * 2 from pow_succ _ _]
    linarith only [z]

/-- The bound for every distance below a power of two. -/
theorem below_fine (h : Limit R ν β P) {L : ℕ} {A : ℝ}
    (hA : ∀ s : ℕ, s ≤ L → ∀ X, ∀ b ∈ brick (others a) m, Fine P (n+1) (paths R a m j X b s) (A * √s)) (i : ℕ) :
    ∀ s : ℕ, s < 2^i → s ≤ L → ∀ X : Axis → ℤ,
      Fine P n (fun y => mean a m j (field R y) X s) (9 * 2^n * A^2 * s) := by
  have := h.prob
  have k1 : (1:ℝ) ≤ 2^n := one_le_pow₀ one_le_two
  have A2 := sq_nonneg A
  induction i with
  | zero =>
    intro s hs _ X
    obtain rfl : s = 0 := by omega
    refine (Fine.zero.mono (by positivity)).of_eq fun y => ?_
    rw [Nat.cast_zero,mean_zero]
  | succ i ih =>
    intro s hs hL X
    rcases lt_or_ge s (2^i) with lt | ge
    · exact ih s lt hL X
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ge
    have ht : t < 2^i := by omega
    have s1 := power_fine h hA i (by omega) X
    have s2 := ih t ht (by omega) (X + ((2^i : ℕ) : ℤ) • unit a)
    have s3 := add_fine (hA (2^i) (by omega) X) (hA t (by omega) (X + ((2^i : ℕ) : ℤ) • unit a)) s1 s2
    rw [Nat.cast_add]
    refine s3.mono ?_
    have r : √((2^i : ℕ) : ℝ) * √t ≤ 2^i := by
      have le : √(t:ℝ) ≤ √((2^i : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast ht.le)
      calc _ ≤ √((2^i : ℕ) : ℝ) * √((2^i : ℕ) : ℝ) := mul_le_mul_of_nonneg_left le (Real.sqrt_nonneg _)
        _ = 2^i := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
          push_cast
          rfl
    have q := mul_le_mul_of_nonneg_left r A2
    have p : A^2 * 2^i ≤ 2^n * (A^2 * 2^i) := le_mul_of_one_le_left (by positivity) k1
    push_cast at q ⊢
    linarith only [q,p]

end

/-- **The mean over all paths of a block.** -/
theorem _root_.Theory.WilsonVacuum.Limit.mean_fine [Extra] {G N : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
    [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)} (h : Limit R ν β P) {a : Axis} {m j n L : ℕ} {A : ℝ}
    (hA : ∀ s : ℕ, s ≤ L → ∀ X, ∀ b ∈ brick (others a) m,
      Fine P (n+1) (fun y => (slack a m j (field R y) X b s : Matrix N N ℂ) - 1) (A*√s))
    (s : ℕ) (hs : s ≤ L) (X : Axis → ℤ) :
    Fine P n (fun y => 𝔼 b ∈ brick (others a) m, ((slack a m j (field R y) X b s : Matrix N N ℂ) - 1))
      (200*(2^n*A^2)*s) := by
  refine (below_fine h hA s s Nat.lt_two_pow_self hs X).mono ?_
  have z : 0 ≤ (2:ℝ)^n * A^2 * s := by positivity
  linarith only [z]

end
end Theory.WilsonClimbMean
