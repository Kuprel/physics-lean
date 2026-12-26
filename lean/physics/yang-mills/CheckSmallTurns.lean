import CheckAdjointDecay
import math.WilsonPenalty

/-!
# Small link changes with quantitative adjoint movement

Divide finitely many Lie exponential curves into n equal steps.
Their chord lengths are O(1/n) and every color vector is moved
by at least a fixed multiple of 1/n times its norm.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open WilsonWalk
namespace Blocking
open YM YM.Lattice YM.Wilson
open scoped Classical

variable {G : Gauge} {c : Side}

open scoped Matrix.Norms.Frobenius

def increment (G : Gauge) (x : G.Color) (n : ℕ) := G.lieExp ((n:ℝ)⁻¹ • x)

theorem mat_power (u : G.El) (n : ℕ) : G.mat (u^n) = G.mat u ^ n := by
  induction n with
  | zero => simp
  | succ n h => rw [pow_succ,pow_succ,G.mat_mul,h]

theorem increment_power (x : G.Color) {n : ℕ} (p : 0 < n) :
    increment G x n ^ n = G.lieExp x := by
  let : NormedAlgebra ℚ G.Mat := .restrictScalars ℚ ℝ _
  apply G.mat_injective
  rw [mat_power,increment,G.mat_lieExp,G.mat_lieExp]
  refine (NormedSpace.exp_nsmul n (G.colorMat ((n:ℝ)⁻¹ • x))).symm.trans ?_
  rw [← map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ (by positivity)]
  rfl

theorem increment_chord (x : G.Color) (n : ℕ) : G.chord (increment G x n) ≤ ‖x‖/n := by
  let f (t : ℝ) := G.mat (G.lieExp (t • x))
  let f' (t : ℝ) := f t * G.colorMat x
  have d (t : ℝ) (_ : t ∈ (univ : Set ℝ)) : HasDerivWithinAt f (f' t) univ t := by
    apply HasDerivAt.hasDerivWithinAt
    unfold f' f
    simp_rw [G.mat_lieExp,map_smul]
    exact hasDerivAt_exp_smul_const _ _
  have b (t : ℝ) (_ : t ∈ (univ : Set ℝ)) : ‖f' t‖ ≤ ‖G.colorMat x‖ :=
    (Gauge.mul_frob_eq _ _ (G.mat_star_mul _)).le
  have r := (convex_univ (𝕜:=ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    d b (mem_univ 0) (mem_univ (n:ℝ)⁻¹)
  have e : f 0 = 1 := by simp [f]
  rw [e,sub_zero,Real.norm_of_nonneg (by positivity),G.colorMat_norm] at r
  change ‖f (n:ℝ)⁻¹ - 1‖ / G.colorScale ≤ _
  rw [div_le_iff₀ G.colorScale_pos]
  apply r.trans
  rw [div_eq_mul_inv]
  exact le_of_eq (by ring)

theorem power_displacement (u : G.El) (v : G.Color) (n : ℕ) :
    ‖G.adjoint (u^n) v - v‖ ≤ n*‖G.adjoint u v-v‖ := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [pow_succ,G.adjoint_mul,Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*_)]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (G.adjoint (u^n) v) _).trans
    rw [← map_sub,G.norm_adjoint]
    exact add_le_add le_rfl h

theorem moving_curves (s : G.Simple) :
    ∃ k : ℕ, 0 < k ∧ ∃ H : Fin k → G.Color, ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
      ∀ v : G.Color, ∃ i, (2*a)*‖v‖ ≤ ‖G.adjoint (G.lieExp (H i)) v - v‖ := by
  let A (x : G.Color) := rotate G (G.lieExp x)
  have c : Continuous (fun p : G.Color × G.Color => A p.1 p.2) :=
    by
      have y := (rotate_cont G).comp
        ((G.lieExp_cont.comp (continuous_fst (Y:=G.Color))).prodMk continuous_snd)
      exact y
  have fixed : ∀ v, (∀ x, A x v = v) → v = 0 := curve_fixed s
  obtain ⟨k,b,H,t⟩ := finite_turns A fixed
  obtain ⟨_,_,l,a,p,q,d⟩ := turns_near A c t
  refine ⟨k,b,H,a,p,q,?_⟩
  intro v
  by_cases e : v = 0
  · exact ⟨⟨0,b⟩,by simp [e]⟩
  have n := norm_pos_iff.mpr e
  obtain ⟨i,r⟩ := d H l (‖v‖⁻¹ • v)
    (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr n),inv_mul_cancel₀ n.ne'])
  rw [map_smul,← smul_add,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr n),
    inv_mul_lt_iff₀ n] at r
  refine ⟨i,?_⟩
  change 2*a*‖v‖ ≤ ‖A (H i) v-v‖
  have w := norm_sub_le (v+A (H i) v) (A (H i) v-v)
  rw [show v+A (H i) v - (A (H i) v-v) = (2:ℝ) • v from by rw [two_smul]; abel,
    norm_smul,Real.norm_of_nonneg (by norm_num)] at w
  linarith only [r,w]

theorem small_rotations (s : G.Simple) :
    ∃ k : ℕ, 0 < k ∧ ∃ C a : ℝ, 0 ≤ C ∧ 0 < a ∧ a ≤ 1 ∧
      ∀ n : ℕ, 0 < n → ∃ U : Fin k → G.El, (∀ i, G.chord (U i) ≤ C/n) ∧
        ∀ v : G.Color, ∃ i, 2*(a/n)*‖v‖ ≤ ‖G.adjoint (U i) v - v‖ := by
  obtain ⟨k,b,H,a,p,q,d⟩ := moving_curves s
  have : Nonempty (Fin k) := ⟨⟨0,b⟩⟩
  obtain ⟨j,_,l⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖H i‖) Finset.univ_nonempty
  refine ⟨k,b,‖H j‖,a,norm_nonneg _,p,q,?_⟩
  intro n r
  refine ⟨fun i => increment G (H i) n,fun i => (increment_chord _ _).trans
    (div_le_div_of_nonneg_right (l i (Finset.mem_univ _)) (by positivity)),?_⟩
  intro v
  obtain ⟨i,w⟩ := d v
  rw [← increment_power _ r] at w
  refine ⟨i,?_⟩
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀' (by positivity)]
  exact w.trans (power_displacement _ _ _)

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.increment_power
#print axioms WilsonPublicCheck.Blocking.increment_chord
#print axioms WilsonPublicCheck.Blocking.power_displacement
#print axioms WilsonPublicCheck.Blocking.small_rotations
