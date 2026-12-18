import math.OperatorResolvent
import math.Stone

/-!
# Generator graphs, intertwiners and phase rotation

Differentiate after an isometric embedding, or remove the phase of a
candidate eigenvalue. The same estimates apply to finite or infinite
volume and require no choice of a spectral representation.
-/
namespace Theory
noncomputable section
open Filter Set Topology
open scoped InnerProductSpace

namespace TimeGenerators
open Complex

section Intertwining
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem graph_iff (U : Stone.Flow E) {x y : E} :
    (x,y) ∈ (Stone.generator U).graph ↔
      HasDerivAt (fun s => U.U s x) (-I • y) 0 := by
  constructor
  · intro h
    obtain ⟨u,a,b⟩ := (Stone.generator U).mem_graph_iff.mp h
    change u.val = x at a
    change Stone.generator U u = y at b
    rw [← a,← b]
    exact Stone.at_zero U u
  intro h
  refine (Stone.generator U).mem_graph_iff.mpr ⟨⟨x,h.differentiableAt⟩,rfl,?_⟩
  change I • deriv (fun s => U.U s x) 0 = y
  rw [h.deriv,smul_smul,mul_neg,I_mul_I,neg_neg,one_smul]

theorem map_graph (U : Stone.Flow E) (V : Stone.Flow F) (J : E →ₗᵢ[ℂ] F)
    (h : ∀ s x, J (U.U s x) = V.U s (J x)) {x y : E}
    (p : (x,y) ∈ (Stone.generator U).graph) :
    (J x,J y) ∈ (Stone.generator V).graph := by
  rw [graph_iff] at p ⊢
  have a := (J.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) p
  change HasDerivAt (fun s => J (U.U s x)) (J (-I • y)) 0 at a
  simpa only [h,map_smul] using a

theorem transfer (U : Stone.Flow E) (V : Stone.Flow F) (J : E →ₗᵢ[ℂ] F)
    (h : ∀ s x, J (U.U s x) = V.U s (J x)) [CompleteSpace E] {r : ℝ}
    (p : EuclideanGap.Resolvent (Stone.generator V) r) :
    EuclideanGap.Resolvent (Stone.generator U) r := by
  obtain ⟨R,_,b⟩ := p
  apply EuclideanGap.invert (Stone.self_adjoint U) (norm_nonneg R)
  intro x y e
  let w : (Stone.generator V).graph := ⟨(J x,J y),map_graph U V J h e⟩
  have a := R.le_opNorm (StoneCayley.shift _ (-(r:ℂ)) w)
  rw [b] at a
  have m : ‖J x‖ ≤ ‖w‖ := norm_fst_le w.val
  have u : StoneCayley.shift _ (-(r:ℂ)) w = J (y - (r:ℂ) • x) := by
    change J y + (-(r:ℂ)) • J x = _
    rw [map_sub,map_smul,neg_smul,sub_eq_add_neg]
  rw [u,J.norm_map] at a
  rw [J.norm_map] at m
  exact m.trans a

end Intertwining

end TimeGenerators

namespace StoneSupport
open Stone
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (F : Flow E) (r : ℝ)

/-- Remove the oscillation at a candidate energy. -/
def rotate (t : ℝ) (x : E) : E :=
  Complex.exp (((r*t : ℝ) : ℂ) * Complex.I) • F.U t x

theorem start (x : E) : rotate F r 0 x = x := by simp [rotate,F.zero]

theorem rotate_norm (x : E) (t : ℝ) : ‖rotate F r t x‖ = ‖x‖ := by
  rw [rotate,norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul,LinearIsometryEquiv.norm_map]

theorem rotate_inner (x y : E) (t : ℝ) :
    ⟪rotate F r t x,y⟫_ℂ = ⟪x,rotate F r (-t) y⟫_ℂ := by
  rw [rotate,rotate,inner_smul_left,inner_smul_right,Stone.move,neg_neg]
  simp [← Complex.exp_conj]

theorem rotate_deriv (x : (generator F).domain) (t : ℝ) :
    HasDerivAt (fun s => rotate F r s x.val)
      (-Complex.I • rotate F r t (generator F x - (r : ℂ) • x.val)) t := by
  have a := (((hasDerivAt_id' t).const_mul r).ofReal_comp.mul_const Complex.I).cexp
  have b := a.smul (schrodinger F x t)
  unfold rotate
  convert b using 1 <;> try rfl
  simp only [mul_one,map_sub,map_smul]
  module

theorem rotate_bound (x : (generator F).domain) (t : ℝ) :
    ‖rotate F r t x.val - x.val‖ ≤ ‖generator F x - (r : ℂ) • x.val‖ * |t| := by
  have b := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := fun s => rotate F r s x.val)
    (C := ‖generator F x - (r : ℂ) • x.val‖)
    (fun s _ => (rotate_deriv F r x s).differentiableAt)
    (fun s _ => by rw [(rotate_deriv F r x s).deriv,norm_smul,norm_neg,Complex.norm_I,
      one_mul,rotate_norm]) (mem_univ 0) (mem_univ t)
  simpa only [start,sub_zero,Real.norm_eq_abs] using b

/-- An orbit estimate on an arbitrary vector can be tested against the
full derivative domain. No differentiability of the vector is required. -/
theorem test_residual (x : E) {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ t, ‖rotate F r t x - x‖ ≤ K * |t|) (v : (generator F).domain) :
    ‖⟪generator F v - (r : ℂ) • v.val,x⟫_ℂ‖ ≤ ‖v.val‖ * K := by
  let f := fun t : ℝ => ⟪rotate F r t v.val,x⟫_ℂ
  have b : ‖deriv f 0‖ ≤ ‖v.val‖ * K := by
    apply norm_deriv_le_of_lip' (by positivity)
    filter_upwards with t
    dsimp only [f]
    rw [start,rotate_inner,← inner_sub_right,sub_zero,Real.norm_eq_abs,mul_assoc]
    apply (norm_inner_le_norm _ _).trans
    exact mul_le_mul_of_nonneg_left (by simpa only [abs_neg] using h (-t)) (norm_nonneg _)
  have a := ((rotate_deriv F r v 0).inner ℂ (hasDerivAt_const (0 : ℝ) x)).deriv
  unfold f at b
  rw [a,inner_zero_right,zero_add,start,inner_smul_left,norm_mul] at b
  simpa only [map_neg,Complex.conj_I,neg_neg,Complex.norm_I,one_mul] using b

theorem resolvent_excludes (h : EuclideanGap.Resolvent (generator F) r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : E, (∀ t, ‖rotate F r t x - x‖ ≤ δ * ‖x‖ * |t|) → x = 0 := by
  obtain ⟨R,hr,_⟩ := h
  let δ := (‖R‖ + 1)⁻¹
  have dp : 0 < δ := by unfold δ; positivity
  have dk : ‖R‖ * δ < 1 := by
    unfold δ
    rw [← div_eq_mul_inv,div_lt_one (by positivity)]
    linarith
  refine ⟨δ,dp,?_⟩
  intro x hx
  obtain ⟨v,ve,ge⟩ := (generator F).mem_graph_iff.mp (R x).property
  have g : generator F v - (r : ℂ) • v.val = x := by
    rw [ge,ve,sub_eq_add_neg,← neg_smul]
    exact hr x
  have b := test_residual F r x (mul_nonneg dp.le (norm_nonneg _)) hx v
  rw [g,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at b
  have norm : ‖v.val‖ ≤ ‖R‖ * ‖x‖ := by
    rw [ve]
    apply le_trans _ (R.le_opNorm x)
    rw [← Submodule.norm_coe,Prod.norm_def]
    exact le_max_left _ _
  by_contra ne
  have a := mul_le_mul_of_nonneg_right norm (mul_nonneg dp.le (norm_nonneg x))
  have c := mul_lt_mul_of_pos_right dk (sq_pos_of_pos (norm_pos_iff.mpr ne))
  linarith only [a,b,c]

theorem eigen_motion {x : E} (h : (x,(r:ℂ) • x) ∈ (generator F).graph) (t : ℝ) :
    F.U t x = Complex.exp (-((r*t : ℝ) : ℂ) * Complex.I) • x := by
  obtain ⟨v,vx,vy⟩ := (generator F).mem_graph_iff.mp h
  change v.val = x at vx
  change generator F v = (r:ℂ) • x at vy
  have a := rotate_bound F r v t
  rw [vx,vy,sub_self,norm_zero,zero_mul,norm_le_zero_iff,sub_eq_zero,rotate] at a
  conv_rhs => rhs; rw [← a]
  rw [neg_mul,Complex.exp_neg,inv_smul_smul₀ (Complex.exp_ne_zero _)]

end StoneSupport
end
end Theory
