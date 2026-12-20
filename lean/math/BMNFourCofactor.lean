import math.BMNThreeCoordinates

/-!
# The leading eigenvalue error from a scaled residual at a simple mode
-/
namespace Theory.PlaneWave.FourLoop
noncomputable section
set_option autoImplicit false

open Matrix Filter Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} {F : Filter α}

theorem cofactor_limit (i : ι) {D : α → Matrix ι ι ℝ} {x : α → ι → ℝ}
    {z w : ι → ℝ} (d : Tendsto D F (𝓝 (diagonal z))) (a : Tendsto x F (𝓝 w)) :
    Tendsto (fun t => ((D t).adjugate *ᵥ x t) i) F
      (𝓝 ((∏ j ∈ Finset.univ.erase i, z j) * w i)) := by
  have p : Continuous (fun y : Matrix ι ι ℝ × (ι → ℝ) => (y.1.adjugate *ᵥ y.2) i) :=
    (continuous_apply i).comp (continuous_fst.matrix_adjugate.matrix_mulVec continuous_snd)
  simpa only [Function.comp_def,adjugate_diagonal,mulVec_diagonal] using
    p.continuousAt.tendsto.comp (d.prodMk_nhds a)

/-- D is the matrix shifted by the true eigenvalue. The trial vector u
need only converge, and the true eigenvectors need no regularity. -/
theorem residual_ratio (i : ι) {D : α → Matrix ι ι ℝ} {u v : α → ι → ℝ}
    {z x y : ι → ℝ} {l q : α → ℝ}
    (d : Tendsto D F (𝓝 (diagonal z)))
    (a : Tendsto u F (𝓝 x)) (b : Tendsto v F (𝓝 y))
    (simple : ∀ j, j ≠ i → z j ≠ 0) (nz : x i ≠ 0)
    (k : ∀ᶠ t in F, (D t).det = 0 ∧ l t ≠ 0 ∧
      D t *ᵥ u t = l t • v t - q t • u t) :
    Tendsto (fun t => q t / l t) F (𝓝 (y i / x i)) := by
  have c : (∏ j ∈ Finset.univ.erase i, z j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => simple j (Finset.mem_erase.mp hj).1
  have p := cofactor_limit i d a
  have s := (cofactor_limit i d b).div p (mul_ne_zero c nz)
  rw [mul_div_mul_left _ _ c] at s
  apply s.congr'
  filter_upwards [k,p.eventually_ne (mul_ne_zero c nz)] with t h hu
  obtain ⟨zero,hl,e⟩ := h
  have r := congrArg (fun w => ((D t).adjugate *ᵥ w) i) e
  rw [mulVec_mulVec,adjugate_mul,zero,zero_smul,zero_mulVec,Pi.zero_apply,
    mulVec_sub,mulVec_smul,mulVec_smul,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul] at r
  rw [Pi.div_apply,div_eq_div_iff hu hl,mul_comm]
  exact sub_eq_zero.mp r.symm

end
end Theory.PlaneWave.FourLoop
