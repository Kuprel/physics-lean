import FromAxioms.NullAlgebraGraphs

/-!
# Bounded preparation from a graph test

For B in a von Neumann algebra, project onto the graph of the adjoint of B divided by s.
Multiplying the upper right block by s gives an operator C in the
same algebra, with norm at most s. The error of CΩ as a trial vector
is controlled by the two errors of the original graph test. This
avoids any assumption that the optimizing graph test is itself a
bounded operator.
-/
namespace FromAxioms.RelativeGraph
noncomputable section
open DoubleCommutant Set Submodule
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def auxiliary (B : H →L[ℂ] H) (s : ℝ) : Submodule ℂ (Pair H) where
  carrier := {p | p.ofLp.2 = s⁻¹ • (star B) p.ofLp.1}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    change p.ofLp.2 + q.ofLp.2 = s⁻¹ • (star B) (p.ofLp.1 + q.ofLp.1)
    rw [map_add,smul_add,show p.ofLp.2 = _ from hp,show q.ofLp.2 = _ from hq]
  smul_mem' := by
    intro c p hp
    change c • p.ofLp.2 = s⁻¹ • (star B) (c • p.ofLp.1)
    rw [map_smul,smul_comm,show p.ofLp.2 = _ from hp]

variable {B T : H →L[ℂ] H} {s : ℝ}

instance complete_aux (B : H →L[ℂ] H) (s : ℝ) : CompleteSpace (auxiliary B s) := by
  have cf : Continuous (fun z : Pair H => z.ofLp.1) := continuous_fst.comp flat.continuous
  have cg : Continuous (fun z : Pair H => z.ofLp.2) := continuous_snd.comp flat.continuous
  exact (isClosed_eq cg (continuous_const.smul ((star B).continuous.comp cf))).completeSpace_coe

instance proj_aux (B : H →L[ℂ] H) (s : ℝ) : (auxiliary B s).HasOrthogonalProjection :=
  HasOrthogonalProjection.ofCompleteSpace _

theorem stable (e : (star B) * T = T * (star B)) (p : Pair H) (hp : p ∈ auxiliary B s) :
    both T p ∈ auxiliary B s := by
  change T p.ofLp.2 = s⁻¹ • (star B) (T p.ofLp.1)
  rw [show p.ofLp.2 = _ from hp,T.map_smul_of_tower]
  exact congrArg (fun x : H => s⁻¹ • x) (DFunLike.congr_fun e.symm p.ofLp.1)

def truncate (B : H →L[ℂ] H) (s : ℝ) := s • block (auxiliary B s).starProjection

theorem truncate_mem (M : VonNeumannAlgebra H) (hb : B ∈ M) (s : ℝ) :
    truncate B s ∈ M := by
  let N := auxiliary B s
  have hm : block N.starProjection ∈ M := by
    change block N.starProjection ∈ M.carrier
    rw [← M.centralizer_centralizer']
    intro T ht
    have e : (star B)*T = T*(star B) := ht _ (star_mem hb)
    have e' : (star B)*(star T) = (star T)*(star B) := by
      simpa only [star_mul] using congrArg star (ht _ hb).symm
    apply ContinuousLinearMap.ext
    intro z
    have w := commute N (stable e) (stable e') (vec 0 z)
    rw [show both T (vec 0 z) = vec 0 (T z) by change vec (T 0) (T z) = _;rw [map_zero]] at w
    exact congrArg (fun p : Pair H => p.ofLp.1) w.symm
  unfold truncate
  rw [← Complex.coe_smul]
  exact M.toStarSubalgebra.toSubalgebra.toSubmodule.smul_mem _ hm

theorem truncate_norm (B : H →L[ℂ] H) (hs : 0 < s) : ‖truncate B s‖ ≤ s := by
  apply ContinuousLinearMap.opNorm_le_bound _ hs.le
  intro z
  let N := auxiliary B s
  have hb : ‖block N.starProjection z‖ ≤ ‖z‖ :=
    (WithLp.norm_fst_le H (N.starProjection (vec 0 z))).trans
      ((N.norm_starProjection_apply_le _).trans_eq (WithLp.norm_toLp_snd 2 H H z))
  change ‖s • block N.starProjection z‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg hs.le]
  exact mul_le_mul_of_nonneg_left hb hs.le

theorem perpendicular_trial (B : H →L[ℂ] H) (a : H) (hs : 0 < s) :
    vec (B a) (-(s • a)) ∈ (auxiliary B s)ᗮ := by
  apply (mem_orthogonal _ _).mpr
  intro p hp
  change p.ofLp.2 = s⁻¹ • (star B) p.ofLp.1 at hp
  rw [WithLp.prod_inner_apply,hp]
  change ⟪p.ofLp.1,B a⟫_ℂ + ⟪s⁻¹ • (star B) p.ofLp.1,-(s • a)⟫_ℂ = 0
  rw [inner_neg_right,← Complex.coe_smul,← Complex.coe_smul,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left,← mul_assoc,Complex.ofReal_inv,
    inv_mul_cancel₀ (by exact_mod_cast hs.ne'),one_mul,add_neg_cancel]

theorem truncate_error (B : H →L[ℂ] H) (x a : H) (hs : 0 < s) :
    ‖x-truncate B s a‖^2 ≤ 2*(‖x-B a‖^2 + ‖star B x‖^2/s^2) := by
  let N := auxiliary B s
  let v := vec x 0
  let w := vec (B a) 0
  let z := vec x (s⁻¹ • star B x)
  have h0 : N.starProjection w = s • N.starProjection (vec 0 a) := by
    have h := (N.starProjection_apply_eq_zero_iff).mpr (perpendicular_trial B a hs)
    rw [show vec (B a) (-(s • a)) = w - s • vec 0 a by
      apply WithLp.ofLp_injective
      simp [vec,w],map_sub,N.starProjection.map_smul_of_tower] at h
    exact sub_eq_zero.mp h
  have h₁ : ‖v - N.starProjection v‖ ≤ s⁻¹ * ‖star B x‖ := by
    have eq : z ∈ N := rfl
    have e := Nᗮ.norm_starProjection_apply_le (v-z)
    rw [map_sub,Submodule.starProjection_orthogonal,sub_apply,sub_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearMap.id_apply,
      starProjection_eq_self_iff.mpr eq,sub_self,sub_zero] at e
    refine e.trans_eq ?_
    rw [show v-z = vec 0 (-(s⁻¹ • star B x)) by
      apply WithLp.ofLp_injective
      simp [v,z,vec],vec,WithLp.norm_toLp_snd,norm_neg,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  have h₂ : ‖N.starProjection v-N.starProjection w‖ ≤ ‖x-B a‖ := by
    rw [← map_sub]
    refine (N.norm_starProjection_apply_le _).trans_eq ?_
    rw [show v-w = vec (x-B a) 0 by apply WithLp.ofLp_injective; simp [v,w,vec],
      vec,WithLp.norm_toLp_fst]
  have h₃ : ‖x-truncate B s a‖ ≤ s⁻¹ * ‖star B x‖ + ‖x-B a‖ := by
    have t := dist_triangle v (N.starProjection v) (N.starProjection w)
    simp only [dist_eq_norm] at t
    have f := (WithLp.norm_fst_le H _).trans (t.trans (add_le_add h₁ h₂))
    rw [h0] at f
    exact f
  refine (pow_le_pow_left₀ (norm_nonneg _) h₃ 2).trans ?_
  rw [show ‖star B x‖^2/s^2 = (s⁻¹ * ‖star B x‖)^2 by
    rw [mul_pow,inv_pow,div_eq_inv_mul]]
  nlinarith only [sq_nonneg (s⁻¹ * ‖star B x‖ - ‖x-B a‖)]
end
end FromAxioms.RelativeGraph
