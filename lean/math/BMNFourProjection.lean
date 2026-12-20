import math.BMNFourCofactor

/-!
# Transferring the cofactor test to cyclic waves
-/
namespace Theory.PlaneWave.FourLoop
noncomputable section
set_option autoImplicit false

open Matrix ThreeLoop FullTrace Filter Topology
variable {J n : ℕ}

theorem project_sub (x y : Line J) :
    project J (x-y) = project J x - project J y := by
  funext i
  exact dotProduct_sub _ _ _

theorem projected_ratio (i : Index J) (v : Line J) :
    let u := standing J (angle J i.val)
    project J v i / project J u i = (u ⬝ᵥ v) / (u ⬝ᵥ u) := by
  dsimp only
  simp only [project,Comparison.mode,Comparison.cosine_eq,smul_dotProduct,smul_eq_mul]
  have h := Modes.multiplicity_pos i.val
  rw [mul_div_mul_left _ _ (show Comparison.scale J i.val ≠ 0 by
    unfold Comparison.scale; positivity),mul_div_mul_left _ _ (by positivity)]

theorem singular (hJ : 2 ≤ J) {M : Operator J} {v : Line J}
    (hv : v ≠ 0) (ev : EvenLine v) (eq : M *ᵥ v = 0) : (compress M).det = 0 := by
  apply exists_mulVec_eq_zero_iff.mp
  refine ⟨project J v,?_,?_⟩
  · intro ne
    apply hv
    rw [← complete hJ ev,ne,map_zero]
  rw [compress_apply,complete hJ ev,eq]
  funext i
  exact dotProduct_zero _

theorem line_ratio {α : Type*} {F : Filter α} (hJ : 2 ≤ J) (i : Index J)
    {D : α → Operator J} {u v : α → Line J} {y : Line J} {l q : α → ℝ}
    (d : Tendsto D F (𝓝 (first J - eigen (angle J i.val) • (1 : Operator J))))
    (a : Tendsto u F (𝓝 (standing J (angle J i.val)))) (b : Tendsto v F (𝓝 y))
    (k : ∀ᶠ t in F, (compress (D t)).det = 0 ∧ l t ≠ 0 ∧ EvenLine (u t) ∧
      D t *ᵥ u t = l t • v t - q t • u t) :
    let w := standing J (angle J i.val)
    Tendsto (fun t => q t / l t) F (𝓝 ((w ⬝ᵥ y) / (w ⬝ᵥ w))) := by
  dsimp only
  rw [← projected_ratio i y]
  have c : Continuous (compress (J := J)) := by
    apply continuous_matrix
    intro r s
    exact continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  have m : Continuous (project J) := continuous_pi fun _ => continuous_const.dotProduct continuous_id
  have t := c.continuousAt.tendsto.comp d
  rw [compress_base hJ] at t
  refine residual_ratio i t (m.continuousAt.tendsto.comp a)
    (m.continuousAt.tendsto.comp b) ?_ (project_ne i) ?_
  · intro j ne
    apply sub_ne_zero.mpr
    rcases lt_or_gt_of_ne ne with h|h
    · exact (Comparison.distinct h (within i)).ne
    exact (Comparison.distinct h (within j)).ne'
  filter_upwards [k] with r hr
  refine ⟨hr.1,hr.2.1,?_⟩
  simp only [Function.comp_apply,compress_apply,complete hJ hr.2.2.1,hr.2.2.2,project_sub,project_smul]

end
end Theory.PlaneWave.FourLoop
