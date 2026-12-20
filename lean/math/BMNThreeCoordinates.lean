import math.BMNThreeCofactor
import math.BMNFullBasis

/-!
# Real perturbations on the reflection-invariant subspace
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open FullTrace Matrix Filter Topology
variable {J : ℕ}

def compress (M : Operator J) : Matrix (Index J) (Index J) ℝ :=
  of fun i j => project J (M *ᵥ Comparison.mode J j.val) i

theorem project_smul (x : Line J) (a : ℝ) :
    project J (a • x) = a • project J x := by
  funext i
  rw [project,dotProduct_smul]
  rfl

theorem compress_apply (M : Operator J) (x : Coefficients J) :
    compress M *ᵥ x = project J (M *ᵥ (assemble J x)) := by
  funext i
  rw [assembled,mulVec_sum,project,dotProduct_sum]
  simp only [mulVec_smul,dotProduct_smul,smul_eq_mul]
  rw [mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem compress_base (hJ : 2 ≤ J) (a : ℝ) :
    compress (first J - a • (1 : Operator J)) =
      diagonal (fun i : Index J => eigen (angle J i.val) - a) := by
  ext i j
  simp only [compress,of_apply,project,sub_mulVec,smul_mulVec,one_mulVec,
    Comparison.mode_eigen hJ,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    Comparison.orthonormal hJ (within i) (within j),← Fin.ext_iff,diagonal_apply]
  by_cases h : i = j <;> simp [h]

theorem project_ne (i : Index J) :
    project J (standing J (angle J i.val)) i ≠ 0 := by
  intro e
  change Comparison.mode J i.val ⬝ᵥ standing J (angle J i.val) = 0 at e
  have h := Comparison.mode_norm (within i)
  conv_lhs at h =>
    rhs
    rw [Comparison.mode,Comparison.cosine_eq]
  rw [dotProduct_smul,dotProduct_smul,e,smul_zero,smul_zero] at h
  exact zero_ne_one h

theorem compress_cont {M : ℝ → Operator J} (h : Continuous M) :
    Continuous (fun t => compress (M t)) := by
  apply continuous_matrix
  intro i j
  exact continuous_const.dotProduct (h.matrix_mulVec continuous_const)

theorem project_cont {x : ℝ → Line J} (h : Continuous x) :
    Continuous (fun t => project J (x t)) :=
  continuous_pi fun _ => continuous_const.dotProduct h

def OnLine (M : Operator J) (b : ℝ) :=
  ∃ u : Line J, u ≠ 0 ∧ EvenLine u ∧ M *ᵥ u = b • u

theorem lift_eigen (hJ : 2 ≤ J) {M : Operator J} {b : ℝ}
    (keep : ∀ u, EvenLine u → EvenLine (M *ᵥ u))
    (h : ∃ x ≠ 0, compress M *ᵥ x = b • x) : OnLine M b := by
  obtain ⟨x,nx,hx⟩ := h
  refine ⟨assemble J x,?_,even_assemble J x,?_⟩
  · intro e
    apply nx
    rw [← FullTrace.recover hJ x,e]
    funext i
    exact dotProduct_zero _
  apply project_injective hJ (keep _ (even_assemble J x)) ((even_assemble J x).smul _)
  rw [← compress_apply,hx,project_smul,FullTrace.recover hJ]


theorem line_enclosure (hJ : 2 ≤ J) (i : Index J)
    {D : ℝ → Operator J} {u v : ℝ → Line J} {h : ℝ → ℝ}
    (d : Continuous D) (a : Continuous u) (b : Continuous v) (s : Continuous h)
    (d₀ : D 0 = first J - eigen (angle J i.val) • (1 : Operator J))
    (s₀ : h 0 = 0) (hu : u 0 = standing J (angle J i.val))
    (ev : ∀ t, EvenLine (u t))
    (keep : ∀ t x, EvenLine x → EvenLine (D t *ᵥ x))
    (k : ∀ t, D t *ᵥ u t = h t • v t) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝 (0:ℝ), ∃ q, OnLine (D t) q ∧ |q| ≤ C*|h t| := by
  have unique (j : Index J) (ne : j ≠ i) :
      eigen (angle J j.val) - eigen (angle J i.val) ≠ 0 := by
    apply sub_ne_zero.mpr
    rcases lt_or_gt_of_ne ne with l|l
    · exact (Comparison.distinct l (within i)).ne
    exact (Comparison.distinct l (within j)).ne'
  have p (t : ℝ) :
      compress (D t) *ᵥ project J (u t) = h t • project J (v t) := by
    rw [compress_apply,complete hJ (ev t),k,project_smul]
  have g := real_enclosure i (compress_cont d) (project_cont a) (project_cont b) s
    (by rw [d₀,compress_base hJ]) s₀ unique (by rw [hu]; exact project_ne i) p
  obtain ⟨C,hC⟩ := g
  refine ⟨C,?_⟩
  filter_upwards [hC] with t ht
  obtain ⟨q,l,r⟩ := ht
  exact ⟨q,lift_eigen hJ (keep t) l,r⟩

end
end Theory.PlaneWave.ThreeLoop
