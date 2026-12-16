import FromAxioms.GraphTruncation
import FromAxioms.VacuumRecovery

/-!
# The optimal two-term preparation error

For a unit vector x let δ(r) be the squared distance from (x,0)
to the scaled relative graph. Its value is the infimum of
‖x - BΩ‖² + ‖B*x‖²/r over bounded B in the complementary algebra.
It decreases with r. The deficit in the entropy integral at r is
(δ(r) - 1/(1+r))/r.
-/

namespace FromAxioms.RelativeGraph
open DoubleCommutant CutEntropy Set Submodule Filter Topology Real
open scoped InnerProductSpace ClosedSubmodule
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a x : H} {M : Algebra H} {r : Param}

def plane (M : Algebra H) (a x : H) (r : Param) :=
  generated (direct M (√(r:ℝ) • a)) x

instance projected_plane (M : Algebra H) (a x : H) (r : Param) :
    (plane M a x r).HasOrthogonalProjection := projected _ _

def residual (M : Algebra H) (a x : H) (r : Param) :=
  ‖vec x 0 - (plane M a x r).starProjection (vec x 0)‖^2

def loss (B : H →L[ℂ] H) (a x : H) (r : Param) :=
  ‖x-B a‖^2 + ‖star B x‖^2/(r:ℝ)

theorem res_nn : 0 ≤ residual M a x r := sq_nonneg _

theorem loss_eq (T : M) :
    loss T.val a x r = ‖vec x 0 - (√(r:ℝ))⁻¹ • direct M (√(r:ℝ) • a) T x‖^2 := by
  have hp := sqrt_pos.mpr r.property
  unfold direct loss
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change _ = ‖x - (√(r:ℝ))⁻¹ • T.val (√(r:ℝ) • a)‖^2 +
    ‖0 - (√(r:ℝ))⁻¹ • star T.val x‖^2
  rw [T.val.map_smul_of_tower,inv_smul_smul₀ hp.ne',zero_sub,norm_neg,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hp.le),mul_pow,inv_pow,sq_sqrt r.property.le,
    div_eq_inv_mul]

theorem minimal (T : M) : residual M a x r ≤ loss T.val a x r := by
  let K := plane M a x r
  let v := vec x 0
  let w := (√(r:ℝ))⁻¹ • direct M (√(r:ℝ) • a) T x
  have hw : w ∈ K := K.smul_mem _ (generator T)
  have e := Kᗮ.norm_starProjection_apply_le (v-w)
  rw [map_sub,starProjection_orthogonal,sub_apply,sub_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply,starProjection_eq_self_iff.mpr hw,sub_self,sub_zero] at e
  rw [loss_eq T]
  exact pow_le_pow_left₀ (norm_nonneg _) e 2

theorem realized {w : Pair H}
    (h : w ∈ span ℝ (range (fun T : M => direct M a T x))) :
    ∃ T : M, w = direct M a T x := by
  induction h using Submodule.span_induction with
  | mem _ hm => obtain ⟨T,rfl⟩ := hm;exact ⟨T,rfl⟩
  | zero => exact ⟨⟨0,M.zero_mem⟩,by simp [direct,vec]; rfl⟩
  | add _ _ _ _ h k =>
    obtain ⟨T,rfl⟩ := h
    obtain ⟨U,rfl⟩ := k
    refine ⟨⟨T.val+U.val,M.add_mem T.property U.property⟩,?_⟩
    apply WithLp.ofLp_injective
    simp [direct,vec]
  | smul c _ _ ih =>
    obtain ⟨T,rfl⟩ := ih
    refine ⟨⟨(c:ℂ) • T.val,M.toSubalgebra.toSubmodule.smul_mem _ T.property⟩,?_⟩
    apply WithLp.ofLp_injective
    simp [direct,vec,star_smul]

theorem approx_loss {ε : ℝ} (hp : 0 < ε) (M : Algebra H) (a x : H) (r : Param) :
    ∃ T : M, loss T.val a x r < residual M a x r + ε := by
  let K := plane M a x r
  let v := vec x 0
  let P := K.starProjection v
  have h : Continuous (fun w : Pair H => ‖v-w‖^2) := by fun_prop
  have g : ∀ᶠ w in 𝓝 P, ‖v-w‖^2 < residual M a x r + ε :=
    h.continuousAt.eventually (gt_mem_nhds (lt_add_of_pos_right _ hp))
  let L := span ℝ (range (fun T : M => direct M (√(r:ℝ) • a) T x))
  have cl : P ∈ closure (L : Set (Pair H)) := K.starProjection_apply_mem v
  obtain ⟨w,hw,hL⟩ := mem_closure_iff_nhds.mp cl _ g
  obtain ⟨T,e⟩ := realized (L.smul_mem (√(r:ℝ)) hL)
  refine ⟨T,?_⟩
  rw [loss_eq T,← e,inv_smul_smul₀ (sqrt_pos.mpr r.property).ne']
  exact hw

theorem res_anti (M : Algebra H) (a x : H) : Antitone (residual M a x) := by
  intro p q h
  by_contra! e
  obtain ⟨T,hT⟩ := approx_loss (sub_pos.mpr e) M a x p
  have m : loss T.val a x q ≤ loss T.val a x p :=
    add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) p.property h)
  linarith [le_trans (minimal T) m]

theorem dense_prep (cyc : Cyclic M a) (x : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : M, ‖x-T.val a‖^2 < ε := by
  let K := orbit M a 0
  have cl : vec x 0 ∈ closure (K : Set (Pair H)) := by
    change vec x 0 ∈ K.topologicalClosure
    rw [← orthogonal_orthogonal_eq_closure]
    apply (mem_orthogonal _ _).mpr
    intro w hw
    have h := cyc.right w.ofLp.1 (fun T ht => by
      have e := (K.mem_orthogonal' w).mp hw (vec (T a) (T 0)) ⟨T,ht,rfl⟩
      simpa [vec] using e)
    change w.fst = 0 at h
    simp [vec,h]
  obtain ⟨w,⟨T,ht,rfl⟩,e⟩ := Metric.mem_closure_iff.mp cl _ (sqrt_pos.mpr hε)
  refine ⟨⟨T,ht⟩,?_⟩
  rw [dist_eq_norm,map_zero,show vec x 0-vec (T a) 0 = vec (x-T a) 0 by
    apply WithLp.ofLp_injective; simp [vec],vec,WithLp.norm_toLp_fst] at e
  exact (Real.lt_sqrt (norm_nonneg _)).mp e

theorem bounded_prep (M : VonNeumannAlgebra H) (a x : H) (r : Param) :
    ∃ T : M.toStarSubalgebra, ‖T.val‖^2 ≤ (r:ℝ) ∧
      ‖x-T.val a‖^2 ≤ 2*(residual M.toStarSubalgebra a x r + 1/(1+(r:ℝ))) := by
  have hr : 0 < (r:ℝ) := r.property
  obtain ⟨B,hB⟩ := approx_loss (show (0:ℝ) < 1/(1+(r:ℝ)) by positivity)
    M.toStarSubalgebra a x r
  refine ⟨⟨_,truncate_mem M (B:=B.val) B.property (√(r:ℝ))⟩,?_,?_⟩
  · exact (pow_le_pow_left₀ (norm_nonneg _) (truncate_norm B.val (sqrt_pos.mpr hr)) 2).trans_eq
      (sq_sqrt hr.le)
  have e := truncate_error B.val x a (sqrt_pos.mpr hr)
  rw [sq_sqrt hr.le] at e
  exact e.trans (mul_le_mul_of_nonneg_left hB.le (by norm_num))

end
end FromAxioms.RelativeGraph
