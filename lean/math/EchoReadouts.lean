import math.UnitaryEcho

/-! The deterministic estimate for one amplified comparison, with explicit constants. -/
noncomputable section
namespace Theory.UnitaryEcho

open scoped Matrix.Norms.L2Operator
open NormedSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

variable {X Y P : Op ι} {T h M d : ℝ}

/-- The actual observable mean. Both evolutions are forward calls of length ≥ T. -/
def signal (P X Y : Op ι) (T h : ℝ) (r : ℕ) : ℝ :=
  read P (extended X Y T h ^ r) (baseline X Y T ^ r)

omit [Nonempty ι] in
theorem signal_eq (P X Y : Op ι) (T h : ℝ) (r : ℕ) :
    signal P X Y T h r = moment P (echo X Y T h r) := read_eq _ _ _

theorem signal_bounded (hX : X ∈ skewAdjoint (Op ι)) (hY : Y ∈ skewAdjoint (Op ι))
    (hP : ‖P‖ ≤ 1) (T h : ℝ) (r : ℕ) : |signal P X Y T h r| ≤ 1 := by
  rw [signal_eq]
  exact moment_le _ _ hP (pair_unit (extended_unit hX hY _ _) (baseline_unit hX hY _) r)

theorem signal_error (hX : X ∈ skewAdjoint (Op ι)) (hY : Y ∈ skewAdjoint (Op ι))
    (hP : ‖P‖ ≤ 1) (hp : tr P = 0)
    (hT : 1 ≤ T) (hh : 0 < h) (hs : h ≤ 1) (hM : 0 < M) (hd : 0 < d)
    (hx : ‖X‖ ≤ M) (hy : ‖Y‖ ≤ 2 * M) (hxy : ‖X - Y‖ ≤ M * d)
    (r : ℕ) (hr : ∀ k : ℕ, k < r → (k : ℝ) * d ≤ h) (hrd : (r : ℝ) * d ≤ 2)
    (hK : 64 * T * M^2 * h = 1) :
    |signal P X Y T h r - r * h * (tr (star P * (X - Y))).re| ≤ r * h * d / 8 := by
  let Z := h • (X - Y)
  let A := extended X Y T h
  let B := baseline X Y T
  have ht : 0 ≤ T := by linarith
  have hA := extended_unit hX hY T h
  have hB := baseline_unit hX hY T
  have hf : ‖pair A B r - 1‖ ≤ r * (h * (M * d)) := by
    apply (pair_close hA hB r).trans
    rw [cancel hX hY]
    exact mul_le_mul_of_nonneg_left ((rel_close hX hY hh.le).trans
      (mul_le_mul_of_nonneg_left hxy hh.le)) (by positivity)
  have hα : ‖A * star B - 1 - Z‖ ≤ h * (h * (3 * M) * (M * d)) := by
    unfold A B Z
    rw [cancel hX hY]
    apply (rel_linear hX hY hh.le).trans
    have : ‖Y‖ + ‖X‖ ≤ 3 * M := by linarith
    gcongr
  have hβ : ‖A * Z * star B - Z‖ ≤ (3 * T * (M*d)) * (h * (M*d)) := by
    apply (sandwich Z (Unitary.star_mem hB)).trans
    have hst : ‖star B - 1‖ = ‖B - 1‖ := by rw [← norm_star (B - 1), star_sub, star_one]
    rw [hst]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · apply (add_le_add (extended_close hX hY ht hh.le) (baseline_close hX hY ht)).trans
      rw [← add_mul]
      have : h + T + T ≤ 3 * T := by linarith
      gcongr
    · unfold Z
      rw [norm_smul, Real.norm_of_nonneg hh.le]
      exact mul_le_mul_of_nonneg_left hxy hh.le
  have hlin := pair_linear hA hB Z r (L := h/d) fun k hk => (le_div_iff₀ hd).mpr (hr k hk)
  have hm := moment_error hP hp (pair A B r) ((r : ℝ) • Z)
  have he : (tr (star P * ((r : ℝ) • Z))).re = r * h * (tr (star P * (X - Y))).re := by
    unfold Z
    rw [mul_smul_comm, mul_smul_comm, tr_smul, tr_smul, Complex.smul_re, Complex.smul_re,
      smul_eq_mul, smul_eq_mul, mul_assoc]
  rw [he] at hm
  rw [signal_eq]
  apply hm.trans
  calc
    _ ≤ r * (h * (h * (3 * M) * (M * d)) + h/d * ((3*T*(M*d)) * (h*(M*d)))) +
          (r * (h * (M*d)))^2 := by
      refine add_le_add (hlin.trans ?_) (pow_le_pow_left₀ (norm_nonneg _) hf _)
      gcongr
    _ = r * h * d * (h * M^2 * (3 + 3*T + r*d)) := by field_simp
    _ ≤ r * h * d * (h * M^2 * (8*T)) := by
      have : 3 + 3*T + r*d ≤ 8*T := by linarith
      gcongr
    _ = _ := by
      have heq : h * M^2 * (8*T) = 1/8 := by linarith
      rw [heq]
      ring

end Theory.UnitaryEcho
end

/-! Error propagation for approximate known controls. -/
noncomputable section
namespace Theory.UnitaryEcho

open scoped Matrix.Norms.L2Operator
open NormedSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

variable {A B A' B' P D D' : Op ι}

omit [Nonempty ι] in
theorem unitary_dist (A : Op ι) (hB : B ∈ unitary (Op ι)) :
    ‖A - B‖ = ‖A * star B - 1‖ := by
  rw [← CStarRing.norm_mul_mem_unitary (A-B) (Unitary.star_mem hB), sub_mul,
    Unitary.mul_star_self_of_mem hB]

omit [Nonempty ι] in
theorem repeated_dist (hA : A ∈ unitary (Op ι)) (hB : B ∈ unitary (Op ι)) (r : ℕ) :
    ‖A ^ r - B ^ r‖ ≤ r * ‖A - B‖ := by
  rw [unitary_dist _ (pow_mem hB r), unitary_dist A hB]
  exact pair_close hA hB r

omit [Nonempty ι] in
theorem pair_dist (hA : A ∈ unitary (Op ι)) (hB : B ∈ unitary (Op ι))
    (hA' : A' ∈ unitary (Op ι)) (hB' : B' ∈ unitary (Op ι)) (r : ℕ) :
    ‖pair A B r - pair A' B' r‖ ≤ r * (‖A - A'‖ + ‖B - B'‖) := by
  have he : pair A B r - pair A' B' r =
      (A^r - A'^r) * star (B^r) + A'^r * star (B^r - B'^r) := by
    rw [pair, pair, star_sub]
    noncomm_ring
  rw [he, mul_add]
  apply (norm_add_le _ _).trans
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (pow_mem hB r)),
    CStarRing.norm_mem_unitary_mul _ (pow_mem hA' r), norm_star]
  exact add_le_add (repeated_dist hA hA' r) (repeated_dist hB hB' r)

theorem moment_dist (hP : ‖P‖ ≤ 1) (hD : D ∈ unitary (Op ι)) (hD' : D' ∈ unitary (Op ι)) :
    |moment P D - moment P D'| ≤ 2 * ‖D - D'‖ := by
  have h (Z : Op ι) : ‖tr (star P * Z)‖ ≤ ‖Z‖ := by
    apply (norm_tr _).trans
    apply (norm_mul_le _ _).trans
    rw [norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _) hP
  unfold moment
  rw [← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  have he : tr (star P * D) * star (tr D) - tr (star P * D') * star (tr D') =
      tr (star P * (D-D')) * star (tr D) + tr (star P * D') * star (tr (D-D')) := by
    rw [mul_sub, tr_sub, tr_sub, star_sub]
    ring
  rw [he, two_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, norm_star, norm_star]
  exact add_le_add
    ((mul_le_of_le_one_right (norm_nonneg _) ((norm_tr D).trans
      (CStarRing.norm_of_mem_unitary hD).le)).trans (h _))
    ((mul_le_of_le_one_left (norm_nonneg _) ((h D').trans
      (CStarRing.norm_of_mem_unitary hD').le)).trans (norm_tr _))

theorem read_stable (hP : ‖P‖ ≤ 1) (hA : A ∈ unitary (Op ι)) (hB : B ∈ unitary (Op ι))
    (hA' : A' ∈ unitary (Op ι)) (hB' : B' ∈ unitary (Op ι)) (r : ℕ) :
    |read P (A^r) (B^r) - read P (A'^r) (B'^r)| ≤ 2 * r * (‖A-A'‖ + ‖B-B'‖) := by
  rw [read_eq, read_eq, mul_assoc]
  exact (moment_dist hP (pair_unit hA hB r) (pair_unit hA' hB' r)).trans
    (mul_le_mul_of_nonneg_left (pair_dist hA hB hA' hB' r) (by norm_num))

end Theory.UnitaryEcho
end

/-! An explicit Choi-state probe and the Born probabilities of the ancilla.
Represent a bipartite vector by its amplitude matrix, scaled by the square root
of its dimension, so the inner product uses a normalized trace. -/
noncomputable section
namespace Theory.UnitaryEcho

open scoped Matrix.Norms.L2Operator
open NormedSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

open Matrix
open scoped Kronecker

omit [DecidableEq ι] [Nonempty ι] in
theorem overlap (X Y : Op ι) :
    tr (star X * Y) = (∑ j, ∑ i, star (X i j) * Y i j) / Fintype.card ι := by
  simp only [tr, Matrix.trace, diag_apply, Matrix.mul_apply, star_eq_conjTranspose,
    conjTranspose_apply]

/-- Normalized squared norm of the sum of the two branches divided by 2. -/
def plusProb (X Y : Op ι) : ℝ := (tr (star (X + Y) * (X + Y))).re / 4

theorem plus_formula (X Y : Op ι) (hX : X ∈ unitary (Op ι)) (hY : Y ∈ unitary (Op ι)) :
    plusProb X Y = (1 + (tr (star X * Y)).re) / 2 := by
  have hadd (A B : Op ι) : tr (A+B) = tr A + tr B := by simp [tr, add_div]
  have h : tr (star Y * X) = star (tr (star X * Y)) := by
    rw [← tr_star, star_mul, star_star]
  unfold plusProb
  rw [star_add, add_mul, mul_add, mul_add, Unitary.star_mul_self_of_mem hX,
    Unitary.star_mul_self_of_mem hY, hadd, hadd, hadd, h, tr_one]
  simp only [Complex.add_re, Complex.one_re, Complex.star_def, Complex.conj_re]
  ring

omit [Nonempty ι] in
theorem tensor_unit {A B : Op ι} (hA : A ∈ unitary (Op ι)) (hB : B ∈ unitary (Op ι)) :
    A ⊗ₖ B ∈ unitary (Op (ι × ι)) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_kronecker,
    ← star_eq_conjTranspose, ← star_eq_conjTranspose, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Unitary.star_mul_self_of_mem hA, Unitary.star_mul_self_of_mem hB,
    Unitary.mul_star_self_of_mem hA, Unitary.mul_star_self_of_mem hB, one_kronecker_one]
  exact ⟨rfl,rfl⟩

omit [DecidableEq ι] [Nonempty ι] in
theorem swap_overlap (P A B : Op ι) :
    tr (star (B ⊗ₖ A) * ((star P * A) ⊗ₖ B)) =
    tr (star B * (star P * A)) * tr (star A * B) := by
  rw [star_eq_conjTranspose, conjTranspose_kronecker,
    ← star_eq_conjTranspose, ← star_eq_conjTranspose, ← mul_kronecker_mul,
    tr, trace_kronecker, Fintype.card_prod, Nat.cast_mul, ← div_mul_div_comm]
  rfl

/-- The input contains B then A. A controlled SWAP followed by a controlled
P† on the first output register changes the controlled branch to (P† A) then B. -/
theorem born (P A B : Op ι) (hP : P ∈ unitary (Op ι)) (hA : A ∈ unitary (Op ι))
    (hB : B ∈ unitary (Op ι)) :
    plusProb (B ⊗ₖ A) ((star P * A) ⊗ₖ B) = (1 + read P A B) / 2 := by
  rw [plus_formula _ _ (tensor_unit hB hA)
    (tensor_unit ((unitary _).mul_mem (Unitary.star_mem hP) hA) hB), swap_overlap]
  rfl

end Theory.UnitaryEcho
end
