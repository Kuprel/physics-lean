import math.BMNDynamicsTime

/-!
# Normalization and total variation of the outgoing mode probabilities
-/
namespace Theory.PlaneWave.Dynamics
noncomputable section
set_option autoImplicit false

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator
variable {M : ℕ} {g : ℝ}
abbrev State (M : ℕ) := EuclideanSpace ℂ (Gap M)

def applyOp (A : Block M) (v : State M) :=
  toEuclideanCLM (n := Gap M) (𝕜 := ℂ) A v

theorem unitary_bound {U : Block M} (h : U ∈ unitary (Block M)) (x : State M) :
    ‖applyOp U x‖ ≤ ‖x‖ := by
  have a : ‖applyOp U x‖ ≤ ‖U‖ * ‖x‖ := U.l2_opNorm_mulVec x.ofLp
  rw [CStarRing.norm_of_mem_unitary h,one_mul] at a
  exact a

theorem unitary_norm {U : Block M} (h : U ∈ unitary (Block M)) (x : State M) :
    ‖applyOp U x‖ = ‖x‖ := by
  apply le_antisymm (unitary_bound h x)
  have a := unitary_bound (Unitary.star_mem h) (applyOp U x)
  unfold applyOp at a
  rwa [← mul_apply_eq_comp,← map_mul,(Unitary.mem_iff.mp h).1,map_one,
    one_apply_eq_self] at a

def probability (x : State M) (i : Gap M) := ‖x i‖^2

theorem normalized {x : State M} (h : ‖x‖ = 1) :
    (∀ i, 0 ≤ probability x i) ∧ ∑ i, probability x i = 1 := by
  refine ⟨fun i => sq_nonneg _,?_⟩
  simp only [probability,← EuclideanSpace.norm_sq_eq,h,one_pow]

theorem variation {x y : State M} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (∑ i, |probability x i - probability y i|)/2 ≤ ‖x-y‖ := by
  have c (z : State M) (hz : ‖z‖ = 1) :
      ∑ i, ‖(x-y) i‖ * ‖z i‖ ≤ ‖x-y‖ := by
    have a := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖(x-y) i‖) (fun i => ‖z i‖)
    rwa [← EuclideanSpace.norm_sq_eq,← EuclideanSpace.norm_sq_eq,Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _),hz,mul_one] at a
  have e (i : Gap M) : |probability x i - probability y i| ≤
      ‖(x-y) i‖ * ‖x i‖ + ‖(x-y) i‖ * ‖y i‖ := by
    rw [probability,probability,← mul_add,sq_sub_sq,abs_mul,mul_comm |‖x i‖ + ‖y i‖|,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le (x i) (y i))
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  apply (Finset.sum_le_sum fun i _ => e i).trans
  rw [Finset.sum_add_distrib,mul_two]
  exact add_le_add (c x hx) (c y hy)

theorem born_bound (J : ℕ) (hg : 0 ≤ g) (t : ℝ) {v : State M} (hv : ‖v‖ = 1) :
    let p := probability (applyOp (bulkRun M J g t) v)
    let q := probability (applyOp (chainRun M J g t) v)
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
      (∑ i, |p i - q i|)/2 ≤ |t| * budget M J g := by
  have a := (unitary_norm (bulk_unitary M J hg t) v).trans hv
  have b := (unitary_norm (chain_unitary M J g t) v).trans hv
  exact ⟨(normalized a).1,(normalized a).2,(normalized b).1,(normalized b).2,
    (variation a b).trans (input_bound hg J t v hv)⟩

end
end Theory.PlaneWave.Dynamics
