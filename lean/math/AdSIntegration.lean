import math.AdSLocalFields

/-!
# The complete global flows integrate the patch Killing algebra
-/
namespace Theory.AdSGlobal
open Matrix
open scoped Matrix.Norms.Operator Topology
noncomputable section

open AdSKilling AdSSymmetry
open AdSBoundary (Field D)
open BTZ (radius)

/-- On the right the projective coordinate annihilated by the row (1,v)
is −v. The basis change is conjugation by diag(1,−1). -/
def mirror (N : Alg) : Alg :=
  ⟨!![N.val 0 0,-N.val 0 1; -N.val 1 0,N.val 1 1],by
    change Matrix.trace !![N.val 0 0,-N.val 0 1; -N.val 1 0,N.val 1 1] = (0:ℝ)
    simp [Matrix.trace,Fin.sum_univ_two,trace_zero]⟩

theorem mirror_twice (N : Alg) : mirror (mirror N) = N := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mirror]

theorem mirror_bracket (M N : Alg) : mirror ⁅M,N⁆ = ⁅mirror M,mirror N⁆ := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mirror,LieRing.of_associative_ring_bracket,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

set_option maxHeartbeats 850000 in
theorem lift_velocity (M N : Alg) (r u v : ℝ) (hr : 0 < r) :
    velocity r u v (-(slope M u + slope N v) - r⁻¹ * (M.val 1 0 + N.val 1 0))
      (quadratic M u + r⁻¹ * (slope M u - slope N v))
      (quadratic N v - r⁻¹ * (slope M u - slope N v)) =
      -M.val * chartMatrix r u v + chartMatrix r u v * (mirror N).val := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [velocity,chartMatrix,quadratic,slope,mirror,trace_zero,Matrix.mul_apply,Fin.sum_univ_two]
    <;> field_simp <;> ring

theorem patch_velocity (M N : Alg) (p : Point) :
    push p (sample (killingVector M N) p) =
      -M.val * (patch p).val + (patch p).val * (mirror N).val := by
  obtain ⟨u,v,r⟩ := fields p M N
  rw [push,r,u,v,lift_velocity M N (radial p) _ _ (Real.exp_pos _)]
  rfl

/-- For a left group action the convention preserving the bracket of vector
fields uses the inverse flow. The resulting velocity agrees in all three coordinates. -/
theorem integrates (M N : Alg) (p : Point) :
    HasDerivAt (fun t => (orbit (-M) (-(mirror N)) (patch p) t).val)
      (push p (sample (killingVector M N) p)) 0 := by
  rw [patch_velocity]
  refine (infinitesimal (-M) (-(mirror N)) (patch p)).congr_deriv ?_
  change -M.val * _ - _ * (-(mirror N).val) = _
  rw [Matrix.mul_neg,sub_neg_eq_add]

theorem all_fields (X : Vec Field)
    (h : lie D X (AdSGravity.metric radius 0 0) = 0) :
    ∃ M N : Alg, ∀ p : Point, HasDerivAt (fun t => (orbit M N (patch p) t).val)
      (push p (sample X p)) 0 := by
  obtain ⟨M,N,rfl⟩ := (killing_sl X).mp h
  exact ⟨_,_,integrates M N⟩


end
end Theory.AdSGlobal
