import math.WilsonSlackA

/-!
# The mean over the paths of a block

Let E_b(X;s) be the loop `slack` for the path b and the distance s, and let M(X;s) be the mean of
E_b(X;s) - 1 over all paths of a block (`mean`). For s = 1 the average of the E_b is 1, so M is of
the second order (`mean_one`). For two distances after each other the means add up, up to a term of
the second order (`mean_add`). For two equal distances the two terms are mirror images of each
other, up to the sign and terms of the second order (`mean_double`). So the sum is smaller than
twice one term by the factor 1 - 1/(4k) in the norm of L^(2k), and M stays of the second order for
all distances (`mean_small`).
-/

set_option autoImplicit false

namespace Theory.WilsonSlackC
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField
open Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonFat Theory.WilsonSlack Theory.WilsonSlackA
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

/-- The mean of the differences from 1 over all paths of a block. -/
def mean (a : Axis) (m j : ℕ) (y : Cell → Uni N) (X : Axis → ℤ) (s : ℤ) : Matrix N N ℂ :=
  𝔼 b ∈ brick (others a) m, ((slack a m j y X b s : Matrix N N ℂ) - 1)

/-! ## Algebra of unitary matrices -/

section
variable (p q r : Uni N)

omit [Extra] in
theorem conj_sub_one : (p : Matrix N N ℂ) * ((q : Matrix N N ℂ) - 1) * (p⁻¹ : Uni N) =
    (p * q * p⁻¹ : Uni N) - 1 := by
  rw [mul_sub,sub_mul,mul_one,← Submonoid.coe_mul,← Submonoid.coe_mul,← Submonoid.coe_mul,
    mul_inv_cancel,Submonoid.coe_one]

omit [Extra] in
/-- The inverse of a matrix near 1. -/
theorem inv_order : (q : Matrix N N ℂ) - 1 = -(((q⁻¹ : Uni N) : Matrix N N ℂ) - 1) +
    (q⁻¹ : Uni N) * (((q : Matrix N N ℂ) - 1) * ((q : Matrix N N ℂ) - 1)) := by
  have h : ((q⁻¹ : Uni N) : Matrix N N ℂ) * q = 1 := by
    rw [← Submonoid.coe_mul,inv_mul_cancel,Submonoid.coe_one]
  have e : ((q⁻¹ : Uni N) : Matrix N N ℂ) * (((q : Matrix N N ℂ) - 1) * ((q : Matrix N N ℂ) - 1)) =
      (q⁻¹ : Uni N) * (q : Matrix N N ℂ) * q - (q⁻¹ : Uni N) * (q : Matrix N N ℂ) -
        (q⁻¹ : Uni N) * (q : Matrix N N ℂ) + (q⁻¹ : Uni N) := by noncomm_ring
  rw [e,h,one_mul]
  abel

omit [Extra] in
/-- The product of two matrices near 1. -/
theorem mul_order : (p : Matrix N N ℂ) * (((p⁻¹ * q * p * r : Uni N) : Matrix N N ℂ) - 1) *
    (p⁻¹ : Uni N) = ((q : Matrix N N ℂ) - 1) +
      (p : Matrix N N ℂ) * ((r : Matrix N N ℂ) - 1) * (p⁻¹ : Uni N) +
      ((q : Matrix N N ℂ) - 1) *
        ((p : Matrix N N ℂ) * ((r : Matrix N N ℂ) - 1) * (p⁻¹ : Uni N)) := by
  have e : p * (p⁻¹ * q * p * r) * p⁻¹ = q * (p * r * p⁻¹) := by group
  rw [conj_sub_one,conj_sub_one,e,Submonoid.coe_mul]
  noncomm_ring

end

/-! ## The mean for one step, for two distances, and for the reflection -/

section
variable {a : Axis} {m j : ℕ} {y : Cell → Uni N} {X : Axis → ℤ}

theorem mean_shift (Z : Axis → ℤ) (s : ℤ) :
    mean a m j (shift Z y) X s = mean a m j y (X + Z) s := by
  simp only [mean,slack_shift]

theorem mean_cont (a : Axis) (m j : ℕ) (X : Axis → ℤ) (s : ℤ) :
    Continuous fun y : Cell → Uni N => mean a m j y X s := by
  unfold mean
  simp only [expect]
  refine Continuous.const_smul (M := ℚ≥0) (α := Matrix N N ℂ)
    (continuous_finsetSum _ fun b _ => ?_) _
  exact (continuous_subtype_val.comp (slack_cont a m j X b s)).sub continuous_const

theorem mean_zero : mean a m j y X 0 = 0 := by
  simp only [mean,slack_zero,Submonoid.coe_one,sub_self,expect_const_zero]

/-- One step: the mean is of the second order. -/
theorem mean_one : ‖mean a m j y X 1‖ ≤ 4 * (‖(slack a m j y X 0 1 : Matrix N N ℂ) - 1‖^2 +
    𝔼 b ∈ brick (others a) m, ‖(slack a m j y X b 1 : Matrix N N ℂ) - 1‖^2) := by
  have k := mid_linear (s := brick (others a) m) (o := 0) (u := fun b => slack a m j y X b 1)
    ⟨0,zero_brick⟩
  rw [mid_slack,Submonoid.coe_one,sub_self,zero_sub,norm_neg] at k
  exact k

/-- Two distances after each other. -/
theorem mean_add (s t : ℤ) : (poles a m (j+1) y (X + s • unit a) t : Matrix N N ℂ) *
    mean a m j y X (s+t) * ((poles a m (j+1) y (X + s • unit a) t)⁻¹ : Uni N) =
      mean a m j y X s + (poles a m (j+1) y (X + s • unit a) t : Matrix N N ℂ) *
        mean a m j y (X + s • unit a) t * ((poles a m (j+1) y (X + s • unit a) t)⁻¹ : Uni N) +
      𝔼 b ∈ brick (others a) m, ((slack a m j y X b s : Matrix N N ℂ) - 1) *
        ((poles a m (j+1) y (X + s • unit a) t : Matrix N N ℂ) *
          ((slack a m j y (X + s • unit a) b t : Matrix N N ℂ) - 1) *
            ((poles a m (j+1) y (X + s • unit a) t)⁻¹ : Uni N)) := by
  rw [mean,mean,mean,mul_expect,expect_mul,mul_expect,expect_mul,← expect_add_distrib,
    ← expect_add_distrib]
  refine expect_congr rfl fun b _ => ?_
  rw [slack_add]
  exact mul_order _ _ _

/-- The norm for two distances after each other. -/
theorem norm_mean_add (s t : ℤ) : ‖mean a m j y X (s+t)‖ ≤ ‖mean a m j y X s‖ +
    ‖mean a m j y (X + s • unit a) t‖ + 𝔼 b ∈ brick (others a) m,
      ‖(slack a m j y X b s : Matrix N N ℂ) - 1‖ *
        ‖(slack a m j y (X + s • unit a) b t : Matrix N N ℂ) - 1‖ := by
  have k := congrArg norm (mean_add (a := a) (m := m) (j := j) (y := y) (X := X) s t)
  rw [norm_mul_uni,norm_uni_mul] at k
  rw [k]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans_eq ?_) ?_)
  · rw [norm_mul_uni,norm_uni_mul]
  · refine (norm_mean _).trans (expect_le_expect fun b _ => ?_)
    refine (norm_mul_le _ _).trans_eq ?_
    rw [norm_mul_uni,norm_uni_mul]

/-- The mean on one side of the slice x_a = 0, seen at the origin. -/
def half (a : Axis) (m j : ℕ) (n : ℕ) (y : Cell → Uni N) : Matrix N N ℂ :=
  (poles a m (j+1) y 0 n : Matrix N N ℂ) * mean a m j y 0 n * ((poles a m (j+1) y 0 n)⁻¹ : Uni N)

theorem norm_half (n : ℕ) : ‖half a m j n y‖ = ‖mean a m j y 0 n‖ := by
  rw [half,norm_mul_uni,norm_uni_mul]

theorem half_cont (a : Axis) (m j n : ℕ) : Continuous (half (N := N) a m j n) := by
  have c := poles_cont (N := N) a m (j+1) 0 n
  exact ((continuous_subtype_val.comp c).mul (mean_cont a m j 0 n)).mul
    (continuous_subtype_val.comp c.inv)

/-- The mirror image consists of the loops on the other side. -/
theorem half_reflect (n : ℕ) : half a m j n (reflectAlong a y) = 𝔼 b ∈ brick (others a) m,
    ((((slack a m j y (-((n:ℤ) • unit a)) b n)⁻¹ : Uni N) : Matrix N N ℂ) - 1) := by
  obtain ⟨W,hW⟩ : ∃ W : Axis → ℤ, W = -((n:ℤ) • unit a) := ⟨_,rfl⟩
  have w : W + (n:ℤ) • unit a = 0 := by rw [hW,neg_add_cancel]
  rw [half,mean,mul_expect,expect_mul,← hW]
  refine expect_congr rfl fun b hb => ?_
  have e : slack a m j (reflectAlong a y) 0 b n = poles a m (j+1) y W n *
      (slack a m j y W b n)⁻¹ * (poles a m (j+1) y W n)⁻¹ := by
    rw [slack_reflect (brick_flat hb),negate_zero,← slack_neg,w]
  rw [poles_reflect_same,negate_zero,poles_neg,zero_sub,← hW,conj_sub_one,e]
  congr 2
  group

/-- **Two equal distances.** The mean is the difference of a function on one side of a slice and its
mirror image, up to terms of the second order. -/
theorem mean_double (n : ℕ) : ‖mean a m j y (-((n:ℤ) • unit a)) (n+n)‖ ≤
    ‖half a m j n y - half a m j n (reflectAlong a y)‖ +
      𝔼 b ∈ brick (others a) m, ‖(slack a m j y (-((n:ℤ) • unit a)) b n : Matrix N N ℂ) - 1‖^2 +
      𝔼 b ∈ brick (others a) m, ‖(slack a m j y (-((n:ℤ) • unit a)) b n : Matrix N N ℂ) - 1‖ *
        ‖(slack a m j y 0 b n : Matrix N N ℂ) - 1‖ := by
  let W : Axis → ℤ := -((n:ℤ) • unit a)
  have w : W + (n:ℤ) • unit a = 0 := neg_add_cancel _
  let E (b : Axis → ℤ) : Uni N := slack a m j y W b n
  let F (b : Axis → ℤ) : Uni N := slack a m j y 0 b n
  let V : Uni N := poles a m (j+1) y 0 n
  have k := mean_add (a := a) (m := m) (j := j) (y := y) (X := W) n n
  rw [w] at k
  have first : mean a m j y W n = -half a m j n (reflectAlong a y) +
      𝔼 b ∈ brick (others a) m, ((E b)⁻¹ : Uni N) *
        (((E b : Matrix N N ℂ) - 1) * ((E b : Matrix N N ℂ) - 1)) := by
    rw [half_reflect,← expect_neg_distrib,← expect_add_distrib]
    exact expect_congr rfl fun b _ => inv_order (E b)
  have all : (V : Matrix N N ℂ) * mean a m j y W (n+n) * (V⁻¹ : Uni N) =
      (half a m j n y - half a m j n (reflectAlong a y)) +
        (𝔼 b ∈ brick (others a) m, ((E b)⁻¹ : Uni N) *
          (((E b : Matrix N N ℂ) - 1) * ((E b : Matrix N N ℂ) - 1))) +
        𝔼 b ∈ brick (others a) m, ((E b : Matrix N N ℂ) - 1) *
          ((V : Matrix N N ℂ) * ((F b : Matrix N N ℂ) - 1) * (V⁻¹ : Uni N)) := by
    refine k.trans ?_
    rw [first]
    change _ + half a m j n y + _ = _
    abel
  have z := congrArg norm all
  rw [norm_mul_uni,norm_uni_mul] at z
  rw [z]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add_right ?_ _)) ?_)
  · refine (norm_mean _).trans (expect_le_expect fun b _ => ?_)
    rw [norm_uni_mul,pow_two]
    exact norm_mul_le _ _
  · refine (norm_mean _).trans (expect_le_expect fun b _ => ?_)
    refine (norm_mul_le _ _).trans_eq ?_
    rw [norm_mul_uni,norm_uni_mul]

end

/-! ## Bounds in the norm of L^(2k) -/

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
  {P : Measure (Cell → G)} {a : Axis} {m j k : ℕ} {X : Axis → ℤ}

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  in
omit [IsTopologicalGroup G] in
theorem half_needs (n : ℕ) :
    Needs (fun e => 0 ≤ e.1 a) fun x : Cell → G => half a m j n (field R x) := by
  refine needs_box R (lo := 0 - rad (others a) (span m (j+1)))
    (hi := 0 + (n:ℤ) • unit a + rad (others a) (span m (j+1))) (fun e he => ?_) fun y y' h => ?_
  · have h1 := he.1 a
    simpa [rad_axis] using h1
  · have p := poles_ahead (m := m) (j := j+1) n h
    have s : mean a m j y 0 n = mean a m j y' 0 n :=
      expect_congr rfl fun b hb => by rw [slack_same hb n h]
    rw [half,half,p,s]

omit [IsTopologicalGroup G] [T2Space G] in
theorem mean_meas [IsFiniteMeasure P] (X : Axis → ℤ) (s : ℤ) :
    AEStronglyMeasurable (fun x => mean a m j (field R x) X s) P :=
  (WilsonField.cont_int P ((mean_cont a m j X s).comp (field_cont R))).aestronglyMeasurable

omit [IsTopologicalGroup G] [T2Space G] in
/-- The bound for two distances after each other. -/
theorem add_small [IsFiniteMeasure P] (hk : 1 ≤ k) {s t : ℕ} {A A' B B' : ℝ}
    (hs : ∀ b ∈ brick (others a) m, Small P (2*(2*k))
      (fun x => (slack a m j (field R x) X b s : Matrix N N ℂ) - 1) A)
    (ht : ∀ b ∈ brick (others a) m, Small P (2*(2*k))
      (fun x => (slack a m j (field R x) (X + (s:ℤ) • unit a) b t : Matrix N N ℂ) - 1) A')
    (ms : Small P (2*k) (fun x => mean a m j (field R x) X s) B)
    (mt : Small P (2*k) (fun x => mean a m j (field R x) (X + (s:ℤ) • unit a) t) B') :
    Small P (2*k) (fun x => mean a m j (field R x) X (s+t)) (B + B' + A * A') := by
  have k2 : 1 ≤ 2*k := by omega
  have z := mul_nonneg (hs 0 zero_brick).nonneg (ht 0 zero_brick).nonneg
  exact ((ms.norm.add k2 mt.norm).add k2 (Small.expect k2 z fun b hb =>
    (hs b hb).norm.mul (ht b hb).norm)).of_le (mean_meas X _) fun x => norm_mean_add _ _

/-- The bound for two equal distances. -/
theorem double_small [Nonempty N] (h : Limit R ν β P) (hk : 1 ≤ k) {n : ℕ} {A B : ℝ}
    (hn : ∀ X, ∀ b ∈ brick (others a) m, Small P (2*(2*k))
      (fun x => (slack a m j (field R x) X b n : Matrix N N ℂ) - 1) A)
    (mn : Small P (2*k) (fun x => mean a m j (field R x) 0 n) B) (X : Axis → ℤ) :
    Small P (2*k) (fun x => mean a m j (field R x) X (n+n)) ((2 - 1/(2*k)) * B + 2 * A^2) := by
  have := h.prob
  have k2 : 1 ≤ 2*k := by omega
  let W : Axis → ℤ := -((n:ℤ) • unit a)
  have ch : Continuous fun x : Cell → G => half a m j n (field R x) :=
    (half_cont a m j n).comp (field_cont R)
  have s1 : Small P (2*k) (fun x => half a m j n (field R x)) B :=
    mn.of_norm_le (WilsonField.cont_int P ch).aestronglyMeasurable fun x => (norm_half n).le
  have s2 := h.fold_sub a ch (half_needs n) hk s1
  have s3 := Small.expect k2 (sq_nonneg A) fun b hb => (hn W b hb).sq
  have z := mul_nonneg (hn W 0 zero_brick).nonneg (hn 0 0 zero_brick).nonneg
  have s4 := Small.expect k2 z fun b hb => (hn W b hb).norm.mul (hn 0 b hb).norm
  have s : Small P (2*k) (fun x => mean a m j (field R x) W (n+n))
      ((2 - 1/(2*k)) * B + 2 * A^2) := by
    refine (((s2.norm.add k2 s3).add k2 s4).mono (by linarith only)).of_le (mean_meas W _)
      fun x => ?_
    rw [field_reflect]
    exact mean_double n
  refine (s.comp (h.translate (X - W))).of_eq fun x => ?_
  rw [field_shift,mean_shift,add_sub_cancel]

omit [IsTopologicalGroup G] [T2Space G] in
/-- The bound for one step. -/
theorem one_small [IsFiniteMeasure P] (hk : 1 ≤ k) {A : ℝ}
    (h1 : ∀ b ∈ brick (others a) m, Small P (2*(2*k))
      (fun x => (slack a m j (field R x) X b 1 : Matrix N N ℂ) - 1) A) :
    Small P (2*k) (fun x => mean a m j (field R x) X 1) (8 * A^2) := by
  have k2 : 1 ≤ 2*k := by omega
  have s := Small.expect k2 (sq_nonneg A) fun b hb => (h1 b hb).sq
  exact ((((h1 0 zero_brick).sq.add k2 s).const_mul (by norm_num : (0:ℝ) ≤ 4)).mono
    (by linarith only)).of_le (mean_meas X _) fun x => mean_one

/-- The bound for the powers of two. -/
theorem power_small [Nonempty N] (h : Limit R ν β P) (hk : 1 ≤ k) {L : ℕ} {A : ℝ}
    (hA : ∀ s : ℕ, s ≤ L → ∀ X, ∀ b ∈ brick (others a) m, Small P (2*(2*k))
      (fun x => (slack a m j (field R x) X b s : Matrix N N ℂ) - 1) (A * √s)) (i : ℕ) :
    2^i ≤ L → ∀ X : Axis → ℤ, Small P (2*k) (fun x => mean a m j (field R x) X (2^i : ℕ))
      (8 * k * A^2 * 2^i) := by
  have := h.prob
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have A2 := sq_nonneg A
  induction i with
  | zero =>
    intro hL X
    have s := one_small (R := R) (X := X) hk (A := A) fun b hb => by
      have s := hA 1 hL X b hb
      simpa only [Nat.cast_one,Real.sqrt_one,mul_one] using s
    refine s.mono ?_
    nlinarith only [mul_le_mul_of_nonneg_right k1 A2]
  | succ i ih =>
    intro hL X
    have e : 2^(i+1) = 2^i + 2^i := by ring
    have hi : 2^i ≤ L := by omega
    have s := double_small h hk (hA _ hi) (ih hi 0) X
    rw [e,Nat.cast_add]
    refine s.mono ?_
    have r : (√((2^i : ℕ) : ℝ))^2 = 2^i := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast
      rfl
    have q : (2 - 1/(2*(k:ℝ))) * (8 * k * A^2 * 2^i) = 16 * k * A^2 * 2^i - 4 * A^2 * 2^i := by
      field_simp
      ring
    have z : 0 ≤ A^2 * 2^i := by positivity
    rw [q,mul_pow,r,show (2:ℝ)^(i+1) = 2^i * 2 from pow_succ _ _]
    linarith only [z]

/-- **The mean is of the second order.** -/
theorem mean_small [Nonempty N] (h : Limit R ν β P) (hk : 1 ≤ k) {L : ℕ} {A : ℝ}
    (hA : ∀ s : ℕ, s ≤ L → ∀ X, ∀ b ∈ brick (others a) m, Small P (2*(2*k))
      (fun x => (slack a m j (field R x) X b s : Matrix N N ℂ) - 1) (A * √s)) (i : ℕ) :
    ∀ s : ℕ, s < 2^i → s ≤ L → ∀ X : Axis → ℤ,
      Small P (2*k) (fun x => mean a m j (field R x) X s) (9 * k * A^2 * s) := by
  have := h.prob
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have A2 := sq_nonneg A
  induction i with
  | zero =>
    intro s hs _ X
    obtain rfl : s = 0 := by omega
    refine (Small.zero.mono (by positivity)).of_eq fun x => ?_
    rw [Nat.cast_zero,mean_zero]
  | succ i ih =>
    intro s hs hL X
    rcases lt_or_ge s (2^i) with lt | ge
    · exact ih s lt hL X
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ge
    have ht : t < 2^i := by omega
    have s1 := power_small h hk hA i (by omega) X
    have s2 := ih t ht (by omega) (X + ((2^i : ℕ) : ℤ) • unit a)
    have s3 := add_small hk (hA (2^i) (by omega) X)
      (hA t (by omega) (X + ((2^i : ℕ) : ℤ) • unit a)) s1 s2
    rw [Nat.cast_add]
    refine s3.mono ?_
    have r : √((2^i : ℕ) : ℝ) * √t ≤ 2^i := by
      have le : √(t:ℝ) ≤ √((2^i : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast ht.le)
      calc _ ≤ √((2^i : ℕ) : ℝ) * √((2^i : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left le (Real.sqrt_nonneg _)
        _ = 2^i := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
          push_cast
          rfl
    have q := mul_le_mul_of_nonneg_left r A2
    have p : A^2 * 2^i ≤ k * (A^2 * 2^i) := le_mul_of_one_le_left (by positivity) k1
    push_cast at q ⊢
    linarith only [q,p]

end

end
end Theory.WilsonSlackC
