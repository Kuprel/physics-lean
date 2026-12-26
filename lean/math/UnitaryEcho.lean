import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! Real-time evolution of skew-Hermitian generators in the Euclidean operator norm. -/
noncomputable section
namespace Theory.UnitaryEcho

open scoped Matrix.Norms.L2Operator
open NormedSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Op (ι : Type) := Matrix ι ι ℂ

/-- The generator includes the factor -i. Only the unknown evolution uses oracle time. -/
def run (X : Op ι) (t : ℝ) := exp (t • X)

/-- The relative evolution is a mathematical comparison, not an oracle call. -/
def rel (X Y : Op ι) (t : ℝ) := run (-Y) t * run X t

variable {X Y : Op ι} {t : ℝ}

theorem run_unit (hX : X ∈ skewAdjoint (Op ι)) (t : ℝ) : run X t ∈ unitary (Op ι) := by
  let +nondep : NormedAlgebra ℚ (Op ι) := .restrictScalars ℚ ℂ _
  apply exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, star_smul, skewAdjoint.mem_iff.mp hX, star_trivial, smul_neg]

theorem run_add (X : Op ι) (s t : ℝ) : run X (s + t) = run X s * run X t := by
  let +nondep : NormedAlgebra ℚ (Op ι) := .restrictScalars ℚ ℂ _
  unfold run
  rw [add_smul, exp_add_of_commute (((Commute.refl X).smul_left s).smul_right t)]

@[simp] theorem run_zero (X : Op ι) : run X 0 = 1 := by simp [run]
@[simp] theorem rel_zero (X Y : Op ι) : rel X Y 0 = 1 := by simp [rel]

theorem rel_deriv (X Y : Op ι) (t : ℝ) :
    HasDerivAt (rel X Y) (run (-Y) t * (X - Y) * run X t) t := by
  have h := (hasDerivAt_exp_smul_const (-Y) t).mul (hasDerivAt_exp_smul_const' X t)
  rw [show run (-Y) t * (X - Y) * run X t =
    run (-Y) t * -Y * run X t + run (-Y) t * (X * run X t) by noncomm_ring]
  exact h

theorem bound_at {f f' : ℝ → Op ι} {D : ℝ} (ht : 0 ≤ t)
    (h : ∀ x, HasDerivAt f (f' x) x)
    (hf : ∀ x, 0 ≤ x → x ≤ t → ‖f' x‖ ≤ D) : ‖f t - f 0‖ ≤ t * D := by
  have h' := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t)
    (fun x _ => (h x).hasDerivWithinAt) (fun x hx => hf x hx.1 hx.2.le) t ⟨ht, le_rfl⟩
  simpa [mul_comm] using h'

theorem rel_close (hX : X ∈ skewAdjoint (Op ι)) (hY : Y ∈ skewAdjoint (Op ι))
    (ht : 0 ≤ t) : ‖rel X Y t - 1‖ ≤ t * ‖X - Y‖ := by
  have h := bound_at (D := ‖X - Y‖) ht (rel_deriv X Y) (by
    intro s _ _
    rw [CStarRing.norm_mul_mem_unitary _ (run_unit hX s),
      CStarRing.norm_mem_unitary_mul _ (run_unit (neg_mem hY) s)])
  simpa using h

theorem run_close (hX : X ∈ skewAdjoint (Op ι)) (ht : 0 ≤ t) :
    ‖run X t - 1‖ ≤ t * ‖X‖ := by
  simpa [rel, run] using (rel_close hX (zero_mem (skewAdjoint (Op ι))) ht)

theorem sandwich {L R : Op ι} (Z : Op ι) (hR : R ∈ unitary (Op ι)) :
    ‖L * Z * R - Z‖ ≤ (‖L - 1‖ + ‖R - 1‖) * ‖Z‖ := by
  rw [show L * Z * R - Z = (L - 1) * Z * R + Z * (R - 1) by noncomm_ring]
  apply (norm_add_le _ _).trans
  rw [CStarRing.norm_mul_mem_unitary _ hR, add_mul, mul_comm ‖R - 1‖]
  exact add_le_add (norm_mul_le _ _) (norm_mul_le _ _)

/-- First-order error proportional to the residual, independent of commutation. -/
theorem rel_linear (hX : X ∈ skewAdjoint (Op ι)) (hY : Y ∈ skewAdjoint (Op ι))
    (ht : 0 ≤ t) :
    ‖rel X Y t - 1 - t • (X - Y)‖ ≤ t * (t * (‖Y‖ + ‖X‖) * ‖X - Y‖) := by
  let f := fun s : ℝ => rel X Y s - s • (X - Y)
  let f' := fun s : ℝ => run (-Y) s * (X - Y) * run X s - (X - Y)
  have hd (x : ℝ) : HasDerivAt f (f' x) x := by
    have h := (hasDerivAt_id' x).smul_const (X-Y)
    rw [one_smul] at h
    exact (rel_deriv X Y x).sub h
  have hf (s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      ‖f' s‖ ≤ t * (‖Y‖ + ‖X‖) * ‖X - Y‖ := by
    apply (sandwich (L := run (-Y) s) (X-Y) (run_unit hX s)).trans
    have hy := run_close (neg_mem hY) hs
    rw [norm_neg] at hy
    rw [mul_add]
    gcongr
    · exact hy.trans (mul_le_mul_of_nonneg_right hst (norm_nonneg _))
    · exact (run_close hX hs).trans (mul_le_mul_of_nonneg_right hst (norm_nonneg _))
  have he := bound_at ht hd hf
  simpa only [f, rel_zero, zero_smul, sub_zero, sub_right_comm (rel X Y t) (t • (X-Y)) 1]
    using he

end Theory.UnitaryEcho
end

/-! Amplification by repeating two forward-only experiments independently. -/
noncomputable section
namespace Theory.UnitaryEcho

open scoped Matrix.Norms.L2Operator
open NormedSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {A B : Op ι}

/-- Relative output of two circuits, as seen by the two-register readout. -/
def pair (A B : Op ι) (r : ℕ) := A ^ r * star (B ^ r)

@[simp] theorem pair_zero (A B : Op ι) : pair A B 0 = 1 := by simp [pair]

theorem pair_succ (A B : Op ι) (r : ℕ) : pair A B (r+1) = A * pair A B r * star B := by
  simp only [pair, pow_succ', star_mul, mul_assoc]

theorem pair_unit (hA : A ∈ unitary (Op ι)) (hB : B ∈ unitary (Op ι)) (r : ℕ) :
    pair A B r ∈ unitary (Op ι) :=
  (unitary _).mul_mem (pow_mem hA _) (Unitary.star_mem (pow_mem hB _))

theorem pair_close (hA : A ∈ unitary (Op ι)) (hB : B ∈ unitary (Op ι))
    (r : ℕ) : ‖pair A B r - 1‖ ≤ r * ‖A * star B - 1‖ := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [pair_succ, show A * pair A B k * star B - 1 =
      A * (pair A B k - 1) * star B + (A * star B - 1) by noncomm_ring]
    apply (norm_add_le _ _).trans
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hB),
      CStarRing.norm_mem_unitary_mul _ hA, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left ih _

theorem pair_linear (hA : A ∈ unitary (Op ι)) (hB : B ∈ unitary (Op ι))
    (Z : Op ι) (r : ℕ) {L : ℝ} (hr : ∀ k : ℕ, k < r → (k : ℝ) ≤ L) :
    ‖pair A B r - 1 - (r : ℝ) • Z‖ ≤
      r * (‖A * star B - 1 - Z‖ + L * ‖A * Z * star B - Z‖) := by
  induction r with
  | zero => simp
  | succ k ih =>
    have hk := hr k (by omega)
    have prev := ih fun j hj => hr j (by omega)
    have hid : pair A B (k+1) - 1 - ((↑(k+1 : ℕ) : ℝ) • Z) =
        A * (pair A B k - 1 - (k : ℝ) • Z) * star B +
        ((A * star B - 1 - Z) + (k : ℝ) • (A * Z * star B - Z)) := by
      rw [pair_succ, Nat.cast_succ, add_smul, one_smul]
      simp only [mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, smul_sub]
      abel
    rw [hid]
    apply (norm_add_le _ _).trans
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hB),
      CStarRing.norm_mem_unitary_mul _ hA, Nat.cast_succ, add_mul, one_mul]
    refine add_le_add prev ((norm_add_le _ _).trans ?_)
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    gcongr

/-- Rightmost operation first. Both unknown calls are forward, of duration T or T+h. -/
def baseline (X Y : Op ι) (T : ℝ) := run X T * run (-Y) T

def extended (X Y : Op ι) (T h : ℝ) := run (-Y) h * run X (h+T) * run (-Y) T

def echo (X Y : Op ι) (T h : ℝ) (r : ℕ) :=
  pair (extended X Y T h) (baseline X Y T) r

variable {X Y : Op ι} {T h : ℝ}

theorem baseline_unit (hX : X ∈ skewAdjoint (Op ι)) (hY : Y ∈ skewAdjoint (Op ι))
    (T : ℝ) : baseline X Y T ∈ unitary (Op ι) :=
  (unitary _).mul_mem (run_unit hX T) (run_unit (neg_mem hY) T)

theorem extended_unit (hX : X ∈ skewAdjoint (Op ι)) (hY : Y ∈ skewAdjoint (Op ι))
    (T h : ℝ) : extended X Y T h ∈ unitary (Op ι) :=
  (unitary _).mul_mem ((unitary _).mul_mem (run_unit (neg_mem hY) h) (run_unit hX _))
    (run_unit (neg_mem hY) T)

theorem cancel (hX : X ∈ skewAdjoint (Op ι)) (hY : Y ∈ skewAdjoint (Op ι)) (T h : ℝ) :
    extended X Y T h * star (baseline X Y T) = rel X Y h := by
  have e : extended X Y T h = rel X Y h * baseline X Y T := by
    simp only [extended, rel, baseline, run_add, mul_assoc]
  rw [e, mul_assoc, Unitary.mul_star_self_of_mem (baseline_unit hX hY T), mul_one]

theorem baseline_close (hX : X ∈ skewAdjoint (Op ι)) (hY : Y ∈ skewAdjoint (Op ι))
    (hT : 0 ≤ T) : ‖baseline X Y T - 1‖ ≤ T * ‖X - Y‖ := by
  have hh := rel_close (neg_mem hY) (neg_mem hX) hT
  simpa only [baseline, rel, neg_neg, neg_sub_neg] using hh

theorem extended_close (hX : X ∈ skewAdjoint (Op ι)) (hY : Y ∈ skewAdjoint (Op ι))
    (hT : 0 ≤ T) (hh : 0 ≤ h) : ‖extended X Y T h - 1‖ ≤ (h + T) * ‖X - Y‖ := by
  have e : extended X Y T h - 1 = (rel X Y h - 1) * baseline X Y T + (baseline X Y T - 1) := by
    simp only [extended, baseline, rel, run_add]
    noncomm_ring
  rw [e, add_mul]
  apply (norm_add_le _ _).trans
  rw [CStarRing.norm_mul_mem_unitary _ (baseline_unit hX hY T)]
  exact add_le_add (rel_close hX hY hh) (baseline_close hX hY hT)

end Theory.UnitaryEcho
end

/-! Trace-overlap readout from two copies of maximally entangled probes. -/
noncomputable section
namespace Theory.UnitaryEcho

open scoped Matrix.Norms.L2Operator
open NormedSpace

variable {ι : Type} [Fintype ι]

open Matrix

/-- Normalized matrix trace. -/
def tr (A : Op ι) : ℂ := A.trace / Fintype.card ι

theorem tr_sub (A B : Op ι) : tr (A - B) = tr A - tr B := by
  simp [tr, sub_div]

theorem tr_smul (c : ℝ) (A : Op ι) : tr (c • A) = c • tr A := by
  rw [tr, tr, trace_smul, Complex.real_smul, Complex.real_smul, mul_div_assoc]

theorem tr_star (A : Op ι) : tr (star A) = star (tr A) := by
  simp [tr, star_eq_conjTranspose, trace_conjTranspose]

theorem tr_cycle (A B : Op ι) : tr (A * B) = tr (B * A) := by
  rw [tr, tr, trace_mul_comm]

variable [DecidableEq ι]

private theorem diag_le (A : Op ι) (i : ι) : ‖A i i‖ ≤ ‖A‖ := by
  let v : EuclideanSpace ℂ ι := PiLp.single 2 i 1
  have h := (PiLp.norm_apply_le _ i).trans (A.l2_opNorm_mulVec v.ofLp)
  change ‖(A *ᵥ v.ofLp) i‖ ≤ ‖A‖ * ‖v‖ at h
  simpa [v, PiLp.ofLp_single, Matrix.mulVec_single_one, Matrix.col] using h

variable [Nonempty ι]

@[simp] theorem tr_one : tr (1 : Op ι) = 1 := by
  rw [tr, trace_one, div_self (by exact_mod_cast Fintype.card_ne_zero)]

theorem norm_tr (A : Op ι) : ‖tr A‖ ≤ ‖A‖ := by
  rw [tr, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  unfold Matrix.trace
  calc
    _ ≤ ∑ i, ‖A.diag i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, ‖A‖ := Finset.sum_le_sum fun i _ => diag_le A i
    _ = _ := by simp [mul_comm]

/-- Real part of the expectation of (P† ⊗ I) SWAP on the Choi states of B and A.
The generator label P already includes -i. -/
def read (P A B : Op ι) : ℝ :=
  (tr (star B * (star P * A)) * tr (star A * B)).re

def moment (P D : Op ι) : ℝ := (tr (star P * D) * star (tr D)).re

omit [Nonempty ι] [DecidableEq ι] in
theorem read_eq (P A B : Op ι) : read P A B = moment P (A * star B) := by
  unfold read moment
  rw [tr_cycle (star B), mul_assoc (star P), ← tr_star, star_mul, star_star,
    tr_cycle B]

theorem moment_le (P D : Op ι) (hP : ‖P‖ ≤ 1) (hD : D ∈ unitary (Op ι)) :
    |moment P D| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_star]
  have h := CStarRing.norm_of_mem_unitary hD
  have hp : ‖tr (star P * D)‖ ≤ 1 := by
    refine (norm_tr _).trans ((norm_mul_le _ _).trans ?_)
    rwa [norm_star, h, mul_one]
  simpa using mul_le_mul hp ((norm_tr D).trans h.le) (norm_nonneg _) zero_le_one

theorem moment_error {P : Op ι} (hP : ‖P‖ ≤ 1) (hp : tr P = 0) (D W : Op ι) :
    |moment P D - (tr (star P * W)).re| ≤ ‖D - 1 - W‖ + ‖D - 1‖ ^ 2 := by
  have hn (U : Op ι) : ‖tr (star P * U)‖ ≤ ‖U‖ := by
    refine (norm_tr _).trans ((norm_mul_le _ _).trans ?_)
    rw [norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _) hP
  unfold moment
  rw [← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  have e : tr (star P * D) * star (tr D) - tr (star P * W) =
      tr (star P * (D - 1 - W)) + tr (star P * (D - 1)) * star (tr (D - 1)) := by
    simp only [mul_sub, mul_one, tr_sub, tr_one, tr_star, hp, star_zero, star_sub, star_one]
    ring
  rw [e, sq]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_star]
  exact add_le_add (hn _) (mul_le_mul (hn _) (norm_tr _) (norm_nonneg _) (norm_nonneg _))

end Theory.UnitaryEcho
end
