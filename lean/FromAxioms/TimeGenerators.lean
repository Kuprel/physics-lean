import FromAxioms.TimeRealization

/-!
# Energy in every timelike frame

Embed the word space after an inverse boost. For each unit timelike
translation group this gives an intertwiner with the same transfer
Hamiltonian, including on the full domain of the Stone generator.
-/
namespace FromAxioms.TimeGenerators
open WightmanDomain PlanePoincare
open ScalarHamiltonian (K vacuum realTime)
open TimeRealization (Space embed)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open Complex
open scoped InnerProductSpace
noncomputable section

section Intertwining
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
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

variable {t : ℝ} {ht : Weak t} (A : Model ht) (M : Space A) (D : Motion M PlanePoincare)

def evolution (a : ℝ) : Stone.Flow M.F where
  U s := D.U (clock a s)
  zero x := by rw [clock_zero,map_one]; rfl
  add s r x := by rw [clock_add,map_mul]; rfl
  strong x := (TimeCovariance.strong A M D x).comp (clock_cont a)

def frame (a : ℝ) : M.F →ₗᵢ[ℂ] K A :=
  (embed A M).comp (D.U (turn (-a))).toLinearIsometry

theorem omega (a : ℝ) : frame A M D a (Ω M).val = vacuum A := by
  change embed A M (D.U _ (Ω M).val) = _
  rw [D.vacuum,TimeRealization.embed_vacuum]

theorem intertwines (a s : ℝ) (x : M.F) :
    frame A M D a ((evolution A M D a).U s x) = (realTime A).U s (frame A M D a x) := by
  have e := congrArg (fun u => D.U u x) (PlanePoincare.conjugate a s)
  rw [map_mul,map_mul] at e
  change D.U (turn (-a)) (D.U (clock a s) x) = D.U (clock 0 s) (D.U (turn (-a)) x) at e
  change embed A M (D.U _ (D.U _ x)) = _
  rw [e]
  exact TimeRealization.embed_time A M D _ _

abbrev H (a : ℝ) := Stone.generator (evolution A M D a)

theorem graph (a : ℝ) {x y : M.F} (h : (x,y) ∈ (H A M D a).graph) :
    (frame A M D a x,frame A M D a y) ∈ (ScalarHamiltonian.H A).graph := by
  rw [← ScalarHamiltonian.generates]
  exact map_graph _ _ _ (intertwines A M D a) h

theorem fixed (a : ℝ) : ((Ω M).val,0) ∈ (H A M D a).graph := by
  rw [graph_iff,smul_zero]
  change HasDerivAt (fun s => D.U (clock a s) (Ω M).val) 0 0
  simp only [D.vacuum]
  exact hasDerivAt_const _ _

theorem energy (a : ℝ) {x y : M.F} (h : (x,y) ∈ (H A M D a).graph) :
    1/16 * ‖x-⟪(Ω M).val,x⟫_ℂ • (Ω M).val‖^2 ≤ (⟪x,y⟫_ℂ).re := by
  have e := ScalarHamiltonian.energy A (graph A M D a h)
  rw [← omega A M D a,(frame A M D a).inner_map_map,(frame A M D a).inner_map_map,
    ← map_smul,← map_sub,(frame A M D a).norm_map] at e
  exact e

theorem unique (a : ℝ) {x : M.F} (h : (x,0) ∈ (H A M D a).graph) :
    ∃ z : ℂ, x = z • (Ω M).val := by
  have e := energy A M D a h
  rw [inner_zero_right,zero_re] at e
  exact ⟨_,sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [e]))⟩

theorem gap (a : ℝ) (r : ℝ) (h : r ∈ Set.Ioo (0:ℝ) (1/16)) :
    (r:ℂ) ∉ EuclideanGap.spectrum (H A M D a) := by
  have e : EuclideanGap.Resolvent (Stone.generator (realTime A)) r := by
    rw [ScalarHamiltonian.generates]
    exact Classical.byContradiction ((ScalarHamiltonian.gap A).2.2 r h)
  exact fun p => p (transfer _ _ _ (intertwines A M D a) e)

end
end FromAxioms.TimeGenerators
