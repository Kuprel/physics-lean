import FromAxioms.GraphResidual

/-!
# The bounded transform of the relative modular operator

Compress the real projection onto the graph to its first coordinate.
The twist on the second coordinate makes the compression complex linear.
Changing the scale of the first coordinate gives the resolvent equation.
-/

namespace FromAxioms.RelativeGraph
noncomputable section
open DoubleCommutant CutEntropy Set Submodule Filter Topology MeasureTheory
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a x u v : H} {M : Algebra H} {r : Param}

def graph (M : Algebra H) (a x : H) := generated (direct M a) x

instance graphProj (M : Algebra H) (a x : H) :
    (graph M a x).HasOrthogonalProjection := projected _ _

theorem graph_map {b : H} {f : Pair H → Pair H} (cf : Continuous f)
    (h : ∀ T : M, f (direct M a T x) ∈ graph M b x)
    {z : Pair H} (hz : z ∈ graph M a x) : f z ∈ graph M b x := by
  suffices (graph M a x : Set _) ⊆ f ⁻¹' (graph M b x : Set _) from this hz
  apply closure_minimal _ ((isClosed_topologicalClosure _).preimage cf)
  intro w hw
  obtain ⟨T,rfl⟩ := realized (M:=M) (a:=a) (x:=x) hw
  exact h T

def twist (c : ℂ) (z : Pair H) := vec (c • z.ofLp.1) (conj c • z.ofLp.2)

theorem twist_mem (c : ℂ) {z : Pair H} (hz : z ∈ graph M a x) :
    twist c z ∈ graph M a x := by
  apply graph_map (f:=twist c) (vec_cont
    (continuous_const.smul (continuous_fst.comp flat.continuous))
    (continuous_const.smul (continuous_snd.comp flat.continuous))) _ hz
  intro T
  let B : M := ⟨c • T.val, M.toSubalgebra.toSubmodule.smul_mem _ T.property⟩
  have e : twist c (direct M a T x) = direct M a B x := by
    simp [twist,direct,vec,B,star_smul]
  rw [e]
  exact generator B

theorem twist_orth (c : ℂ) {z : Pair H} (hz : z ∈ (graph M a x)ᗮ) :
    twist c z ∈ (graph M a x)ᗮ := by
  apply (mem_orthogonal' _ _).mpr
  intro w hw
  have h := (mem_orthogonal' _ _).mp hz _ (twist_mem (conj c) hw)
  simp only [twist,WithLp.prod_inner_apply,vec,starRingEnd_self_apply,
    ClosedSubmodule.inner_real_eq_re_inner,inner_smul_right,inner_smul_left] at h ⊢
  exact h

theorem twist_proj (c : ℂ) (M : Algebra H) (a x u : H) :
    (graph M a x).starProjection (vec (c • u) 0) =
      twist c ((graph M a x).starProjection (vec u 0)) := by
  let K := graph M a x
  let z := K.starProjection (vec u 0)
  have e : twist c (vec u 0 - z) = vec (c • u) 0 - twist c z := by
    apply WithLp.ofLp_injective
    simp [twist,vec,smul_sub]
  have h := twist_orth c (sub_starProjection_mem_orthogonal (K:=K) (vec u 0))
  rw [e,← K.starProjection_apply_eq_zero_iff,map_sub,
    starProjection_eq_self_iff.mpr (twist_mem c (K.starProjection_apply_mem _))] at h
  exact sub_eq_zero.mp h

def compression (M : Algebra H) (a x : H) : H →L[ℂ] H where
  toFun u := ((graph M a x).starProjection (vec u 0)).ofLp.1
  map_add' u v := by
    rw [show vec (u+v) 0 = vec u 0 + vec v 0 by
      apply WithLp.ofLp_injective; simp [vec],map_add]
    rfl
  map_smul' c u := by rw [twist_proj];rfl
  cont := continuous_fst.comp (flat.continuous.comp
    ((graph M a x).starProjection.continuous.comp (vec_cont continuous_id continuous_const)))

theorem compression_re (M : Algebra H) (a x u v : H) :
    (⟪compression M a x u,v⟫_ℂ).re =
      ⟪(graph M a x).starProjection (vec u 0),vec v 0⟫_ℝ := by
  rw [WithLp.prod_inner_apply,ClosedSubmodule.inner_real_eq_re_inner]
  change _ = (⟪compression M a x u,v⟫_ℂ).re + ⟪_,(0:H)⟫_ℝ
  rw [inner_zero_right,add_zero]

theorem compression_sq (M : Algebra H) (a x u : H) :
    (⟪compression M a x u,u⟫_ℂ).re = ‖(graph M a x).starProjection (vec u 0)‖^2 := by
  rw [compression_re]
  exact (graph M a x).re_inner_starProjection_eq_normSq _

theorem compression_positive (M : Algebra H) (a x : H) :
    (compression M a x).IsPositive := by
  refine ⟨?_,fun u => (sq_nonneg _).trans_eq (compression_sq M a x u).symm⟩
  have e (u v : H) : (⟪compression M a x u,v⟫_ℂ).re = (⟪u,compression M a x v⟫_ℂ).re := by
    rw [← inner_conj_symm u (compression M a x v),Complex.conj_re,compression_re,
      compression_re,real_inner_comm,(graph M a x).inner_starProjection_left_eq_right]
  intro u v
  apply Complex.ext (e u v)
  have h := e u (Complex.I • v)
  simp only [map_smul,inner_smul_right,Complex.mul_re,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_sub,neg_inj] at h
  exact h

theorem compression_norm (M : Algebra H) (a x : H) :
    ‖compression M a x‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  let K := graph M a x
  exact (WithLp.norm_fst_le H (K.starProjection (vec u 0))).trans
    ((K.norm_starProjection_apply_le _).trans_eq (WithLp.norm_toLp_fst 2 H H u))

theorem scaled_mem {z : Pair H} (h : z ∈ graph M a x) (r : Param) :
    vec ((r:ℝ) • z.ofLp.1) (Real.sqrt r • z.ofLp.2) ∈ plane M a x r := by
  let f := fun w : Pair H => vec ((r:ℝ) • w.ofLp.1) (Real.sqrt r • w.ofLp.2)
  apply graph_map (f:=f) (b:=Real.sqrt r • a) (vec_cont
    (continuous_const.smul (continuous_fst.comp flat.continuous))
    (continuous_const.smul (continuous_snd.comp flat.continuous))) _ h
  intro T
  have e : f (direct M a T x) = Real.sqrt r • direct M (Real.sqrt r • a) T x := by
    apply WithLp.ofLp_injective
    change ((r:ℝ) • T.val a,Real.sqrt r • star T.val x) =
      (Real.sqrt r • T.val (Real.sqrt r • a),Real.sqrt r • star T.val x)
    rw [T.val.map_smul_of_tower,smul_smul,Real.mul_self_sqrt r.property.le]
  rw [e]
  exact Submodule.smul_mem _ _ (generator T)

theorem scaled_orth {z : Pair H} (h : z ∈ (graph M a x)ᗮ) (r : Param) :
    vec z.ofLp.1 (Real.sqrt r • z.ofLp.2) ∈ (plane M a x r)ᗮ := by
  apply generated_perp.mpr
  intro T
  have e := generated_perp.mp h T
  rw [WithLp.prod_inner_apply] at e ⊢
  change ⟪z.ofLp.1,T.val a⟫_ℝ + ⟪z.ofLp.2,star T.val x⟫_ℝ = 0 at e
  change ⟪z.ofLp.1,T.val (Real.sqrt r • a)⟫_ℝ +
    ⟪Real.sqrt r • z.ofLp.2,star T.val x⟫_ℝ = 0
  rw [T.val.map_smul_of_tower,real_inner_smul_left,real_inner_smul_right,← mul_add,e,mul_zero]

theorem resolvent_eq (M : Algebra H) (a x u : H) (r : Param) :
    compression M (Real.sqrt r • a) x (u + ((r:ℝ)-1) • compression M a x u) =
      (r:ℝ) • compression M a x u := by
  let z := (graph M a x).starProjection (vec u 0)
  let w := vec ((r:ℝ) • z.ofLp.1) (Real.sqrt r • z.ofLp.2)
  let b := u + ((r:ℝ)-1) • z.ofLp.1
  have h : vec b 0 - w ∈ (plane M a x r)ᗮ := by
    convert scaled_orth (sub_starProjection_mem_orthogonal (K:=graph M a x) (vec u 0)) r using 1
    apply WithLp.ofLp_injective
    change (b - (r:ℝ) • z.ofLp.1,0 - Real.sqrt r • z.ofLp.2) =
      (u-z.ofLp.1,Real.sqrt r • (0-z.ofLp.2))
    simp [b,sub_smul,add_sub_assoc]
    exact (sub_eq_add_neg _ _).symm
  rw [← starProjection_apply_eq_zero_iff,map_sub,
    starProjection_eq_self_iff.mpr (scaled_mem ((graph M a x).starProjection_apply_mem _) r)] at h
  exact congrArg (fun y : Pair H => y.ofLp.1) (sub_eq_zero.mp h)

end
end FromAxioms.RelativeGraph
