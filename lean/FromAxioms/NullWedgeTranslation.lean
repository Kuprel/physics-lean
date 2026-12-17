import FromAxioms.NullWedgePackets
import FromAxioms.WedgeGroup

/-!
# Null translations are onto in the wedge vacuum representation

The test-function action is only a semigroup. To show that its Hilbert
space implementation is unitary, test a vector orthogonal to its range
against still later translates. The opposite edge of the translation
strip brings the same translation to the orthogonal vector.
-/

namespace FromAxioms.NullWedge
noncomputable section
open WedgeTest WedgeCorrelation WeylVacuum ModularStrip CyclicIsometry
  Filter Topology
open scoped NNReal Real ComplexConjugate InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : Spectrum} (V : Vacuum S H)

theorem implementation (b : ℝ≥0) :
    ∃ T : H →ₗᵢ[ℂ] H, ∀ f, T (vector V f) = vector V (advance b f) := by
  apply extension (vector V) _ V.cyclic
  intro f g
  simp only [gram,overlap,together]

def step (b : ℝ≥0) := (implementation V b).choose

theorem step_vector (b : ℝ≥0) (f : Test) :
    step V b (vector V f) = vector V (advance b f) :=
  (implementation V b).choose_spec f

theorem step_add (b c : ℝ≥0) (x : H) :
    step V (b+c) x = step V b (step V c x) := by
  apply determine (a:=vector V) V.cyclic (A:=step V (b+c))
    (B:=(step V b).comp (step V c)) _ x
  intro f
  change step V (b+c) (vector V f) = step V b (step V c (vector V f))
  rw [step_vector,step_vector,step_vector,add]

theorem boundary_left (x : H) (g : Test) :
    Boundary (fun t => ⟪x,step V (radius t) (vector V g)⟫_ℂ)
      (fun t => ⟪step V (radius t) x,vector V g⟫_ℂ) := by
  let v := vector V g
  let K : Submodule ℂ H :=
    { carrier := {y | Boundary (fun t => ⟪y,step V (radius t) v⟫_ℂ)
          (fun t => ⟪step V (radius t) y,v⟫_ℂ)}
      zero_mem' := by simpa using Boundary.const (0:ℂ)
      add_mem' := by
        intro y z hy hz
        simp only [Set.mem_ofPred_eq,map_add,inner_add_left] at *
        exact Boundary.add hy hz
      smul_mem' := by
        intro c y hy
        simp only [Set.mem_ofPred_eq,map_smul,inner_smul_left] at *
        exact Boundary.scale hy (conj c) }
  have closed : IsClosed (K : Set H) := by
    apply IsSeqClosed.isClosed
    intro a y ha hy
    change Boundary (fun t => ⟪y,step V (radius t) v⟫_ℂ)
      (fun t => ⟪step V (radius t) y,v⟫_ℂ)
    apply Boundary.limit (u:=fun n t => ⟪a n,step V (radius t) v⟫_ℂ)
      (v:=fun n t => ⟪step V (radius t) (a n),v⟫_ℂ) ha
    · refine ModularGraph.uniform (b:=fun n => ‖y-a n‖*‖v‖)
        (by simpa using (ModularGraph.norm_diff hy).mul_const ‖v‖) (fun n t => ?_)
      rw [← inner_sub_left]
      simpa only [LinearIsometry.norm_map] using
        norm_inner_le_norm (𝕜:=ℂ) (y-a n) (step V (radius t) v)
    refine ModularGraph.uniform (b:=fun n => ‖y-a n‖*‖v‖)
      (by simpa using (ModularGraph.norm_diff hy).mul_const ‖v‖) (fun n t => ?_)
    rw [← inner_sub_left,← map_sub]
    simpa only [LinearIsometry.norm_map] using
      norm_inner_le_norm (𝕜:=ℂ) (step V (radius t) (y-a n)) v
  have gen (f : Test) : vector V f ∈ K := by
    change Boundary (fun t => ⟪vector V f,step V (radius t) (vector V g)⟫_ℂ)
      (fun t => ⟪step V (radius t) (vector V f),vector V g⟫_ℂ)
    simp only [step_vector,gram]
    exact boundary S f g
  change x ∈ K
  rw [full (a:=vector V) V.cyclic closed gen]
  exact Submodule.mem_top

theorem translated_total (b : ℝ≥0) :
    Total (fun f => vector V (advance b f)) := by
  intro x hx
  by_cases hb : b = 0
  · simp only [hb,zero] at hx
    exact V.cyclic _ hx
  apply V.cyclic
  intro f
  change ⟪vector V f,x⟫_ℂ = 0
  change ∀ g, ⟪vector V (advance b g),x⟫_ℂ = 0 at hx
  obtain ⟨F,hF,l,r⟩ := boundary_left V x (advance b f)
  obtain ⟨G,hG,l',r'⟩ := Boundary.const (0:ℂ)
  have e : Set.EqOn F G strip := hF.unique hG fun t => by
    simp only [l,l',step_vector]
    rw [← add,add_comm,add,← inner_conj_symm,hx,map_zero]
  let s := Real.log b / (-π)
  have hp : 0 < (b:ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero hb)
  have hs : radius s = b := by
    apply NNReal.eq
    change Real.exp (-π * (Real.log b / (-π))) = _
    rw [mul_div_cancel₀ _ (neg_ne_zero.mpr Real.pi_ne_zero),Real.exp_log hp]
  have eq := e (right_mem s)
  simp only [r,r',hs] at eq
  rw [← step_vector,(step V b).inner_map_map] at eq
  rw [← inner_conj_symm,eq,map_zero]

theorem onto (b : ℝ≥0) : Function.Surjective (step V b) := by
  change Function.Surjective (step V b).toLinearMap
  apply LinearMap.range_eq_top.mp
  exact full (translated_total V b) (step V b).isometry.isClosedEmbedding.isClosed_range
    (fun f => ⟨vector V f,step_vector V b f⟩)

def forward (b : ℝ≥0) := LinearIsometryEquiv.ofSurjective (step V b) (onto V b)

theorem forward_vector (b : ℝ≥0) (f : Test) :
    forward V b (vector V f) = vector V (advance b f) := step_vector V b f

def translateBy (t : ℝ) :=
  (forward V t.toNNReal).trans (forward V (-t).toNNReal).symm

theorem action {t : ℝ} (b c : ℝ≥0) (h : t + b = c) (f : Test) :
    translateBy V t (vector V (advance b f)) = vector V (advance c f) := by
  rw [translateBy,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_eq,
    forward_vector,forward_vector,← add,← add]
  have e : t.toNNReal + b = (-t).toNNReal + c := by
    apply NNReal.eq
    simp only [NNReal.coe_add,Real.coe_toNNReal']
    rcases le_total 0 t with hp|hp
    · rw [max_eq_left hp,max_eq_right (neg_nonpos.mpr hp)]
      linarith
    rw [max_eq_right hp,max_eq_left (neg_nonneg.mpr hp)]
    linarith
  rw [e]

theorem positive (b : ℝ≥0) (f : Test) :
    translateBy V b (vector V f) = vector V (advance b f) := by
  simpa only [zero] using action V (t:=b) 0 b (by simp) f

theorem origin (x : H) : translateBy V 0 x = x := by
  simp [translateBy]

theorem group (t u : ℝ) (x : H) :
    translateBy V t (translateBy V u x) = translateBy V (t+u) x := by
  let b : ℝ≥0 := ⟨|t|+|u|,by positivity⟩
  let c : ℝ≥0 := ⟨u+b,by change 0 ≤ u + (|t|+|u|); linarith [neg_le_abs u,abs_nonneg t]⟩
  let d : ℝ≥0 := ⟨t+c,by change 0 ≤ t + (u+(|t|+|u|)); linarith [neg_le_abs u,neg_le_abs t]⟩
  refine determine (translated_total V b)
    (A:=((translateBy V u).trans (translateBy V t)).toLinearIsometry)
    (B:=(translateBy V (t+u)).toLinearIsometry) (fun f => ?_) x
  change translateBy V t (translateBy V u (vector V (advance b f))) =
    translateBy V (t+u) (vector V (advance b f))
  rw [action V b c (t:=u) rfl,action V c d (t:=t) rfl,
    action V b d (t:=t+u) (add_assoc t u b)]

theorem vacuum (t : ℝ) : translateBy V t V.Ω = V.Ω := by
  have e (b : ℝ≥0) : forward V b V.Ω = V.Ω := by
    have h : advance b 0 = 0 := rfl
    simpa [vector,h,V.unit] using forward_vector V b 0
  rw [translateBy,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_eq,e,e]

end
end FromAxioms.NullWedge
