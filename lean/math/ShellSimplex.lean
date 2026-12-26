import math.ShellRigidity

/-!
# A sharp sample threshold in each positive dimension

Centre and rescale the coordinate vectors in the hyperplane perpendicular
to the vector of ones. For the resulting regular simplex, two unequal
scales and exponents give exactly the same probabilities. Every pair of
distinct vertices nevertheless has a different distance in the two fits.
-/
namespace Theory.ShellRigidity
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ScalarProbe Real
open scoped InnerProductSpace

variable {m : ℕ}
abbrev Ambient (m : ℕ) := EuclideanSpace ℝ (Fin (m+1))

def ones (m : ℕ) : Ambient m := WithLp.toLp 2 (fun _ => (1:ℝ))

theorem ones_sq (m : ℕ) : ⟪ones m,ones m⟫_ℝ = (m:ℝ)+1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [ones,dotProduct]

theorem ones_ne (m : ℕ) : ones m ≠ 0 := by
  intro h
  have k := ones_sq m
  rw [h,inner_zero_left] at k
  exact (show 0 < (m:ℝ)+1 by positivity).ne k

def vertex (i : Fin (m+1)) : Ambient m :=
  √(1/((m:ℝ)*(m+1:ℝ))) • (((m:ℝ)+1) • EuclideanSpace.single i 1 - ones m)

theorem perp (i : Fin (m+1)) : vertex i ∈ (ℝ ∙ ones m)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right,vertex,
    real_inner_smul_right,inner_sub_right,real_inner_smul_right,ones_sq,
    EuclideanSpace.inner_single_right]
  simp [ones]

theorem vertices (hm : 0 < m) (i j : Fin (m+1)) :
    ⟪vertex i, vertex j⟫_ℝ = if i = j then 1 else -1/(m:ℝ) := by
  have h : 0 < (m:ℝ) := by positivity
  rw [vertex,vertex,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,
    sq_sqrt (by positivity),inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    ones_sq, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right]
  by_cases e : i = j <;> simp [ones,PiLp.single_apply,e] <;> field_simp <;> ring

theorem simplex (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hm : 0 < m) (dim : Module.finrank ℝ E = m) :
    ∃ x : Fin (m+1) → E, (∀ i, ‖x i‖ = 1) ∧ Function.Injective x ∧
      ∀ i j, i ≠ j → ⟪x i,x j⟫_ℝ = -1/(m:ℝ) := by
  let : Fact (Module.finrank ℝ (Ambient m) = m+1) := ⟨by simp [Ambient]⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) m (ones_ne m)
  let c := (stdOrthonormalBasis ℝ E).reindex (finCongr dim)
  let T := b.repr.trans c.repr.symm
  let x : Fin (m+1) → E := fun i => T ⟨vertex i,perp i⟩
  have dot (i j : Fin (m+1)) : ⟪x i,x j⟫_ℝ = if i = j then 1 else -1/(m:ℝ) := by
    unfold x
    rw [T.inner_map_map]
    exact vertices hm i j
  refine ⟨x,?_,?_,fun i j hij => (dot i j).trans (ite_eq_right hij)⟩
  · intro i
    have h := dot i i
    rw [ite_eq_left rfl,real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (x i)]
  intro i j h
  by_contra ne
  have a := dot i j
  rw [h,dot,ite_eq_left rfl,ite_eq_right ne] at a
  have n : -1/(m:ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  linarith

/-- The bound of m + 2 is necessary even if both fits use exactly
the same directions. The exponents can be chosen to be two and four. -/
theorem obstruction (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hm : 0 < m) (dim : Module.finrank ℝ E = m) :
    ∃ (x : Fin (m+1) → E) (u v : ℝ),
      (∀ i, ‖x i‖ = 1) ∧ Function.Injective x ∧ 0 < u ∧ 0 < v ∧
      (∀ i j, signal 2 u ((1-⟪x i,x j⟫_ℝ)/2) = signal 4 v ((1-⟪x i,x j⟫_ℝ)/2)) ∧
      ∀ i j, i ≠ j → 1+u*(1-⟪x i,x j⟫_ℝ) = 7 ∧ 1+v*(1-⟪x i,x j⟫_ℝ) = 3 := by
  obtain ⟨x,hx,hi,k⟩ := simplex E hm dim
  let u := 6*(m:ℝ)/(m+1:ℝ)
  let v := 2*(m:ℝ)/(m+1:ℝ)
  have t (i j) (h : i ≠ j) :
      1+u*(1-⟪x i,x j⟫_ℝ) = 7 ∧ 1+v*(1-⟪x i,x j⟫_ℝ) = 3 := by
    rw [k i j h]
    unfold u v
    constructor <;> field_simp <;> ring
  refine ⟨x,u,v,hx,hi,by unfold u; positivity,by unfold v; positivity,?_,t⟩
  intro i j
  by_cases e : i = j
  · subst j
    simp [signal,hx]
  obtain ⟨a,b⟩ := t i j e
  rw [signal,signal,show 1+u*((1-⟪x i,x j⟫_ℝ)/2) = 4 by linarith,
    show 1+v*((1-⟪x i,x j⟫_ℝ)/2) = 2 by linarith]
  norm_num

end
end Theory.ShellRigidity
