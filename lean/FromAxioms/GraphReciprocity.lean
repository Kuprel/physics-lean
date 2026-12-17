import FromAxioms.GraphCompression
import FromAxioms.CutStateInvariance

/-!
# The reciprocal graph on the opposite algebra

For cyclic and separating a, the graph for M' with the vectors
interchanged is the orthogonal complement of the graph for M after
reversing the second coordinate. Consequently the two compressions
sum to the identity, also when x has nontrivial support projections.
-/
namespace FromAxioms.RelativeGraph
noncomputable section
open DoubleCommutant CutEntropy Set Submodule
open scoped InnerProductSpace ClosedSubmodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a x : H} {M : VonNeumannAlgebra H}

def reflect (z : Pair H) := vec z.ofLp.1 (-z.ofLp.2)

omit [CompleteSpace H] in
theorem continuous_reflect : Continuous (reflect (H:=H)) :=
  vec_cont (continuous_fst.comp flat.continuous) (continuous_snd.comp flat.continuous).neg

theorem reflect_mem (c : Cyclic M.toStarSubalgebra a) {z : Pair H}
    (h : z ∈ (graph M.toStarSubalgebra a x)ᗮ) :
    reflect z ∈ graph M.commutant.toStarSubalgebra x a := by
  rw [graph,cores c] at h
  have incl : (generated (dual M.toStarSubalgebra a) x : Set (Pair H)) ⊆
      (reflect (H:=H)) ⁻¹' (graph M.commutant.toStarSubalgebra x a : Set (Pair H)) := by
    apply closure_minimal _ ((isClosed_topologicalClosure _).preimage continuous_reflect)
    intro w hw
    obtain ⟨Y,rfl⟩ := dual_span (M:=M) (a:=a) (x:=x) hw
    let B : M.commutant.toStarSubalgebra := ⟨Y.val,(opposite_eq M).subset Y.property⟩
    change reflect (dual M.toStarSubalgebra a Y x) ∈ graph M.commutant.toStarSubalgebra x a
    have e : reflect (dual M.toStarSubalgebra a Y x) = direct M.commutant.toStarSubalgebra x B a := by
      simp [reflect,dual,direct,vec,B]
    rw [e]
    exact generator B
  exact @incl z h

theorem reflect_back (c : Cyclic M.toStarSubalgebra a) {z : Pair H}
    (h : z ∈ graph M.commutant.toStarSubalgebra x a) :
    reflect z ∈ (graph M.toStarSubalgebra a x)ᗮ := by
  rw [graph,cores c]
  have incl : (graph M.commutant.toStarSubalgebra x a : Set (Pair H)) ⊆
      (reflect (H:=H)) ⁻¹' (generated (dual M.toStarSubalgebra a) x : Set (Pair H)) := by
    apply closure_minimal _ ((isClosed_topologicalClosure _).preimage continuous_reflect)
    intro w hw
    obtain ⟨Y,rfl⟩ := realized (M:=M.commutant.toStarSubalgebra) (a:=x) (x:=a) hw
    let B : opposite M.toStarSubalgebra := ⟨Y.val,by rw [opposite_eq]; exact Y.property⟩
    exact generator B
  exact @incl z h

theorem reciprocal (c : Cyclic M.toStarSubalgebra a) (x : H) :
    compression M.commutant.toStarSubalgebra x a = 1 - compression M.toStarSubalgebra a x := by
  let K := graph M.toStarSubalgebra a x
  let L := graph M.commutant.toStarSubalgebra x a
  apply ContinuousLinearMap.ext
  intro y
  let v := vec y 0
  have e : reflect (v-K.starProjection v) = v-reflect (K.starProjection v) := by
    apply WithLp.ofLp_injective
    simp [v,vec,reflect]
  have hv := reflect_mem c (sub_starProjection_mem_orthogonal (K:=K) v)
  rw [e] at hv
  have hw : reflect (K.starProjection v) ∈ Lᗮ := by
    apply (mem_orthogonal' _ _).mpr
    intro w h
    have k := (mem_orthogonal _ _).mp (reflect_back c h) _ (K.starProjection_apply_mem v)
    simp only [reflect,vec,WithLp.prod_inner_apply,inner_neg_left,inner_neg_right] at k ⊢
    exact k
  have pr := starProjection_eq_self_iff.mpr hv
  rw [map_sub,L.starProjection_apply_eq_zero_iff.mpr hw,sub_zero] at pr
  exact congrArg (fun z : Pair H => z.ofLp.1) pr

end
end FromAxioms.RelativeGraph
