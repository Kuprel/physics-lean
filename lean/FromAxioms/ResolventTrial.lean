import FromAxioms.ResolventLoss
import FromAxioms.ResolventLinks

/-!
# The relative resolvent lemma

Project (Y b,0) to the relative graph of M at (c,b), where Y belongs
to the commutant. The first component is A c for a bounded A in M.
After rescaling the first reference vector the orthogonality equations
give the two coefficients needed for modular transport.
-/
namespace FromAxioms.RelativeGraph.Resolvent
noncomputable section
open DoubleCommutant Submodule Set
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {a b c x y u v : H} {B X Y : H →L[ℂ] H}

open CutEntropy

theorem pythagoras {G : Submodule ℝ (Pair H)} [G.HasOrthogonalProjection]
    {z : Pair H} (hz : z ∈ G) (w : Pair H) :
    ‖w-z‖^2 = ‖w-G.starProjection w‖^2 + ‖G.starProjection w-z‖^2 := by
  have e := (mem_orthogonal' _ _).mp (sub_starProjection_mem_orthogonal (K:=G) w) _
    (G.sub_mem (G.starProjection_apply_mem w) hz)
  simpa only [sub_add_sub_cancel,sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real e

theorem trial_eq (B : H →L[ℂ] H) (b c w : H) :
    ‖vec w 0 - vec (B c) (star B b)‖^2 = ‖w-B c‖^2 + ‖star B b‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖w-B c‖^2 + ‖0 - star B b‖^2 = _
  rw [zero_sub,norm_neg]

theorem optimize (hc : Standard M c) (hy : Y ∈ M.commutant) (b : H) :
    ∃ A ∈ M, A c = C M c b (Y b) ∧ ‖A‖ ≤ 1+‖Y‖ := by
  let G := graph M.toStarSubalgebra c b
  let w := vec (Y b) 0
  let p := G.starProjection w
  apply realize hc.there (by positivity)
  intro T ht
  have k : (G : Set (Pair H)) ⊆ {z | ‖T p.ofLp.1‖ ≤
      (1+‖Y‖)*‖T c‖ + ‖T‖*‖p-z‖} := by
    apply closure_minimal _ (isClosed_le continuous_const (continuous_const.add
      (continuous_const.mul (continuous_const.sub continuous_id).norm)))
    intro z hz
    obtain ⟨B,rfl⟩ := realized (M:=M.toStarSubalgebra) (a:=c) (x:=b) hz
    obtain ⟨A,ha,hn,hf⟩ := improve hy c b (B:=B.val) B.property
    let z := vec (A c) (star A b)
    have az : z ∈ G := generator (f:=direct M.toStarSubalgebra c) (x:=b) ⟨A,ha⟩
    have bz : vec (B.val c) (star B.val b) ∈ G := generator B
    have d : ‖p-z‖ ≤ ‖p-direct M.toStarSubalgebra c B b‖ := by
      rw [← trial_eq,← trial_eq,pythagoras az,pythagoras bz,add_le_add_iff_left] at hf
      exact le_of_sq_le_sq hf (norm_nonneg _)
    have e : T (A c) = A (T c) :=
      (DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp ht A ha) c).symm
    have sub : ‖p.ofLp.1 - A c‖ ≤ ‖p-z‖ := WithLp.norm_fst_le H (p-z)
    change ‖T p.ofLp.1‖ ≤ (1+‖Y‖)*‖T c‖ + ‖T‖*‖p-direct M.toStarSubalgebra c B b‖
    refine (norm_le_norm_add_norm_sub' (T p.ofLp.1) (T (A c))).trans (add_le_add ?_ ?_)
    · rw [e]
      exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    rw [← map_sub]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (sub.trans d) (norm_nonneg _))
  have e : ‖T p.ofLp.1‖ ≤ (1+‖Y‖)*‖T c‖ + ‖T‖*‖p-p‖ := k (G.starProjection_apply_mem w)
  rw [sub_self,norm_zero,mul_zero,add_zero] at e
  exact e

def Triple (M : VonNeumannAlgebra H) (b c : H) (l : ℝ) (Y X : H →L[ℂ] H) : Prop :=
  X ∈ M ∧ Y ∈ M.commutant ∧ ∀ T ∈ M, ⟪T c,Y b⟫_ℂ =
    (l:ℂ)*⟪T c,star X c⟫_ℂ + (l:ℂ)⁻¹*⟪X b,star T b⟫_ℂ

theorem exists_triple (hc : Standard M c) (hy : Y ∈ M.commutant) (b : H)
    {l : ℝ} (hl : 0 < l) : ∃ X, Triple M b c l Y X := by
  let r : Param := ⟨l^2,sq_pos_of_pos hl⟩
  have h : Standard M (l • c) := by
    have e : Real.sqrt (r:ℝ) = l := Real.sqrt_sq hl.le
    rw [← e]
    exact ⟨hc.here.scaled _,hc.there.scaled _⟩
  obtain ⟨A,ha,eq,_⟩ := optimize h hy b
  have d := second_link h b (Y b)
  have j := first_link M (l • c) b (Y b)
  rw [← eq] at j d
  have f := j.unique h (link (l • c) b ha)
  rw [f] at d
  refine ⟨star A,star_mem ha,hy,fun T ht => ?_⟩
  have e := (link (l • c) b ht).adjoint d
  have k := congrArg (starRingEnd ℂ) e
  simp only [inner_conj_symm] at k
  simp only [T.map_smul_of_tower,A.map_smul_of_tower,inner_sub_right,
    ← Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at k
  rw [star_star]
  have hn : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  field_simp
  linear_combination -k

end
end FromAxioms.RelativeGraph.Resolvent
