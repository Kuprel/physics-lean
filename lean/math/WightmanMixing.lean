import math.WightmanCovariance
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Clustering, weak limits and invariant rays

The weak limit of a clustering sequence of unitaries is projection
onto the vacuum. This singles out the vacuum even among rays whose
vectors can change phase at each step.
-/
namespace Theory.WightmanDomain.Motion
noncomputable section
open GramCompletion Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {T G : Type*} [Group G] [MulAction G T]
  {w : Moments T} {M : Model w.core} (D : Motion M G) {a : ℕ → G}

theorem mixing (h : Cluster w a) (x y : M.F) :
    Tendsto (fun n => ⟪x,D.U (a n) y⟫_ℂ) atTop
      (𝓝 (⟪x,(Ω M).val⟫_ℂ * ⟪(Ω M).val,y⟫_ℂ)) := by
  have first : Equicontinuous (fun n (u : M.F) => ⟪u,D.U (a n) y⟫_ℂ) := by
    apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ ‖y‖₊
    intro n
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm,← inner_sub_left,dist_eq_norm,mul_comm]
    simpa using norm_inner_le_norm (𝕜 := ℂ) (u-v) (D.U (a n) y)
  refine M.dense.induction_on x (first.isClosed_setOfPred_tendsto
    (f := fun u => ⟪u,(Ω M).val⟫_ℂ * ⟪(Ω M).val,y⟫_ℂ) (by fun_prop)) ?_
  intro z
  have second : Equicontinuous (fun n (u : M.F) => ⟪M.j z,D.U (a n) u⟫_ℂ) := by
    apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ ‖M.j z‖₊
    intro n
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm,← inner_sub_right,← map_sub,dist_eq_norm]
    simpa only [LinearIsometryEquiv.norm_map,coe_nnnorm] using
      norm_inner_le_norm (𝕜 := ℂ) (M.j z) (D.U (a n) (u-v))
  refine M.dense.induction_on y (second.isClosed_setOfPred_tendsto
    (f := fun u => ⟪M.j z,(Ω M).val⟫_ℂ * ⟪(Ω M).val,u⟫_ℂ) (by fun_prop)) ?_
  intro q
  induction q using WightmanDomain.induction with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add,inner_add_right,mul_add]
    exact hu.add hv
  | smul b u hu =>
    simp only [map_smul,inner_smul_right,mul_left_comm ⟪M.j z,(Ω M).val⟫_ℂ b]
    exact hu.const_mul _
  | word r =>
    rw [show ⟪(Ω M).val,M.j (ket r)⟫_ℂ = w.W r from correlation M [] r]
    exact D.cluster h z r

theorem invariant_ray (h : Cluster w a) (v : M.F)
    (ray : ∀ n, ∃ c : ℂ, D.U (a n) v = c • v) :
    v = ⟪(Ω M).val,v⟫_ℂ • (Ω M).val := by
  by_cases hv : v = 0
  · simp [hv]
  let u := v - ⟪(Ω M).val,v⟫_ℂ • (Ω M).val
  have orth : ⟪u,(Ω M).val⟫_ℂ = 0 := by
    unfold u
    rw [inner_sub_left,inner_smul_left,inner_conj_symm,normalized,mul_one,sub_self]
  have ht := (D.mixing h u v).norm
  rw [orth,zero_mul,norm_zero] at ht
  have val (n : ℕ) : ‖⟪u,D.U (a n) v⟫_ℂ‖ = ‖⟪u,u⟫_ℂ‖ := by
    obtain ⟨c,eq⟩ := ray n
    have e : ‖c‖ = 1 := by
      have t := (D.U (a n)).norm_map v
      rw [eq,norm_smul] at t
      exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hv) (t.trans (one_mul _).symm)
    have k : ⟪u,u⟫_ℂ = ⟪u,v⟫_ℂ := by
      conv_lhs => rhs; unfold u
      rw [inner_sub_right,inner_smul_right,orth,mul_zero,sub_zero]
    rw [eq,inner_smul_right,norm_mul,e,one_mul,k]
  simp_rw [val] at ht
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ht)))

end
end Theory.WightmanDomain.Motion
