import math.BMNDynamicsStability
import math.BMNDynamicsComplex

/-!
# A real-time error bound on all normalized inputs
-/
namespace Theory.PlaneWave.Dynamics
noncomputable section
set_option autoImplicit false

open Comparison Matrix Filter Topology
open scoped Matrix.Norms.L2Operator
variable {M J : ℕ} {g : ℝ}

/-- Exact error remaining after removing the known difference at infinite charge. -/
def rest (M J : ℕ) (g : ℝ) := ‖discrepancy M J g - extend (difference M g)‖

def budget (M J : ℕ) (g : ℝ) := g^3 * (M:ℝ)^6/8 + rest M J g

theorem rest_limit (M : ℕ) (hg : 0 < g) :
    Tendsto (fun J : ℕ => (J:ℝ)*rest M J g) atTop (𝓝 0) := by
  simpa only [norm_smul,Real.norm_eq_abs,Nat.abs_cast,norm_zero,
    rest] using (complex_rate M hg).norm

theorem operator_bound (M : ℕ) (hg : 0 ≤ g) :
    ‖extend (difference M g)‖ ≤ g^3*(M:ℝ)^6/8 := by
  let d (i : Gap M) := (difference M g i i:ℂ)
  have e : extend (difference M g) = diagonal d := by
    ext i j
    rw [extend_entry,diagonal_apply]
    split
    · subst i
      rfl
    · rename_i h
      rw [diagonal_difference,ite_eq_right h,Complex.ofReal_zero]
  rw [e,l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [show d i = (difference M g i i:ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs]
  exact (cubic_bound hg i i).trans (by gcongr; exact Nat.le_of_lt_succ i.isLt)

theorem total_bound (M J : ℕ) (hg : 0 ≤ g) :
    ‖discrepancy M J g‖ ≤ budget M J g := by
  have h := norm_add_le (extend (difference M g)) (discrepancy M J g - extend (difference M g))
  rw [add_sub_cancel] at h
  exact h.trans (add_le_add_left (operator_bound M hg) _)

def bulkRun (M J : ℕ) (g t : ℝ) :=
  star (W M J g) * evolution (string M J g) t * W M J g

def chainRun (M J : ℕ) (g t : ℝ) := evolution (traceOp M J g) t

theorem bulk_unitary (M J : ℕ) (hg : 0 ≤ g) (t : ℝ) :
    bulkRun M J g t ∈ unitary (Block M) := by
  have h := isometry M J hg
  exact mul_mem (mul_mem (Unitary.star_mem h) (evolution_unitary (string_star M J hg) t)) h

theorem chain_unitary (M J : ℕ) (g t : ℝ) : chainRun M J g t ∈ unitary (Block M) :=
  evolution_unitary (trace_star M J g) t

theorem dynamics_bound (M J : ℕ) (hg : 0 ≤ g) (t : ℝ) :
    ‖bulkRun M J g t - chainRun M J g t‖ ≤ |t| * budget M J g :=
  (time_bound (string_star M J hg) (trace_star M J g) (isometry M J hg) t).trans
    (mul_le_mul_of_nonneg_left (total_bound M J hg) (abs_nonneg _))

theorem input_bound (hg : 0 ≤ g) (J : ℕ) (t : ℝ)
    (v : EuclideanSpace ℂ (Gap M)) (hv : ‖v‖ = 1) :
    ‖toEuclideanCLM (n := Gap M) (𝕜 := ℂ) (bulkRun M J g t) v - toEuclideanCLM (n := Gap M) (𝕜 := ℂ) (chainRun M J g t) v‖ ≤
      |t| * budget M J g := by
  rw [← _root_.sub_apply,← map_sub]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  rw [hv,mul_one,l2_opNorm_toEuclideanCLM]
  exact dynamics_bound M J hg t

end
end Theory.PlaneWave.Dynamics
