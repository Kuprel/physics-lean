import FromAxioms.ModularLocality

/-!
# The action of a change of relative powers on its defining vector

Use the other resolvent identity on the support of the opposite
algebra. Equality there implies equality of the two vectors since
they have the same norm and the target lies in that support.
-/
namespace FromAxioms.RelativeGraph.Resolvent
noncomputable section
open DoubleCommutant Submodule Set
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {a b c x y u v : H} {B X Y : H →L[ℂ] H}

open ModularSpectrum Filter Topology StripIntegral

open CutEntropy (UnitaryOp)

variable {θ φ : ℝ}

def reverseFlow (M : VonNeumannAlgebra H) (a b : H) (t : ℝ) : UnitaryOp H :=
  (flow M a b).U (-t)

theorem reverse_cont (M : VonNeumannAlgebra H) (a b x : H) :
    Continuous (fun t => reverseFlow M a b t x) :=
  ((flow M a b).strong x).comp continuous_id'.neg

theorem Packet.back_band (p : Packet M a b v) (y : H) :
    Band (fun z => ⟪v,p.oper (-z) y⟫_ℂ) 1 := by
  obtain ⟨A,_,h⟩ := p.bound
  refine ⟨(innerSL ℂ v).differentiable.comp
    ((p.diff.comp differentiable_id.neg).clm_apply (differentiable_const _)),
    ‖v‖*(A*‖y‖),?_⟩
  intro z hz
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (((p.oper (-z)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (h _ (by simpa using hz)) (norm_nonneg _))) (norm_nonneg _))

theorem Packet.back_form (p : Packet M a b v) (y : H) (z : ℂ) :
    ⟪v,p.oper (-z) y⟫_ℂ = ⟪p.atTime (conj (-z)),y⟫_ℂ := by
  rw [Packet.atTime,← p.adjoint,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

theorem vector_corners (h : OnVector M b c (scale φ) (scale θ) 1 X)
    (p : Packet M.commutant c b v) (t : ℝ) :
    StripIntegral.matrix (reverseFlow M.commutant c b) b v t =
      edges (scale φ) (edges (scale θ) (fun z =>
        ⟪v,p.oper (-z) (X b)⟫_ℂ)) (axis t) := by
  have e := h _ _ _ (p.step (axis t))
  rw [one_apply_eq_self] at e
  rw [StripIntegral.matrix,reverseFlow,Stone.move,neg_neg,← p.time,e,corners]
  simp only [Packet.back_form]
  simp only [map_add,map_one,map_neg,
    show conj (axis t) = -axis t by simp [axis],neg_add,neg_neg]

theorem vector_weak (h : OnVector M b c (scale φ) (scale θ) 1 X)
    (hc : Standard M c) (hv : v ∈ orbitSpace M.commutant b) :
    sample θ (mean φ (StripIntegral.matrix (reverseFlow M.commutant c b) b v)) =
      StripIntegral.mass * (StripIntegral.mass * ⟪v,X b⟫_ℂ) := by
  let f := fun z => sample θ (mean φ (StripIntegral.matrix (reverseFlow M.commutant c b) b z))
  let g := fun z : H => StripIntegral.mass * (StripIntegral.mass * ⟪z,X b⟫_ℂ)
  have cf : Continuous f := (matrix_cont (reverse_cont M.commutant c b) θ φ).comp
    (continuous_const.prodMk continuous_id')
  have cg : Continuous g :=
    continuous_const.mul (continuous_const.mul (continuous_id.inner continuous_const))
  refine closure_minimal ?_ (isClosed_eq cf cg) (packets_on hc.swap hv)
  rintro y ⟨p⟩
  have e := two (p.back_band (X b)) θ φ
  rw [← funext (vector_corners h p)] at e
  simp only [neg_zero,Packet.oper,SpectralPhases.run_zero,
    one_apply_eq_self] at e
  exact e

theorem on_vector (ha : Standard M a) (hc : Standard M c) (b : H) (t : ℝ) :
    change M a b c t b = (flow M.commutant c b).U (-t) b := by
  let v := (flow M.commutant c b).U (-t) b
  have hv : v ∈ orbitSpace M.commutant b := flow_mem hc.swap (self_mem _ _) _
  have e : ⟪v,change M a b c t b⟫_ℂ = ⟪v,v⟫_ℂ := by
    refine two_separate (matrix_bound (strong M a b c) b v)
      (matrix_bound (reverse_cont M.commutant c b) b v) ?_ t
    intro θ φ
    obtain ⟨X,h,g⟩ := twice (k:=scale φ) (l:=scale θ) b hc (scale_pos _) (scale_pos _)
      (one_mem M)
    rw [weak_on h ha hc (self_mem M b),vector_weak g hc hv]
  change _ = v
  rw [← sub_eq_zero,← norm_eq_zero,← sq_eq_zero_iff,norm_sub_rev,norm_sub_sq (𝕜:=ℂ),e,
    inner_self_eq_norm_sq,LinearIsometryEquiv.norm_map,
    (change M a b c t).norm_map]
  ring

end
end FromAxioms.RelativeGraph.Resolvent
