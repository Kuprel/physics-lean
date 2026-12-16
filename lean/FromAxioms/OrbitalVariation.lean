import Mathlib

/-!
# Constrained variations on a complex orbital space

The space can be an incomplete form domain. A real rotation into an
orthogonal test vector and a rotation into its imaginary multiple test
both components of the first variation.
-/
namespace FromAxioms.OrbitalVariation
open Complex
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

structure Herm (F : H → H → ℂ) : Prop where
  symm : ∀ x y, F y x = conj (F x y)
  add : ∀ x y z, F x (y+z) = F x y + F x z
  smul : ∀ x y (c : ℂ), F x (c • y) = c * F x y

def circle (x z : H) (t : ℝ) := (Real.cos t : ℂ) • x + (Real.sin t : ℂ) • z

theorem derivative {F : H → H → ℂ} (h : Herm F) (x z : H) :
    HasDerivAt (fun t => F (circle x z t) (circle x z t)) (F x z + conj (F x z)) 0 := by
  have eq (t : ℝ) : F (circle x z t) (circle x z t) =
      (Real.cos t : ℂ)*((Real.cos t : ℂ)*F x x + (Real.sin t : ℂ)*F x z) +
      (Real.sin t : ℂ)*((Real.cos t : ℂ)*F z x + (Real.sin t : ℂ)*F z z) := by
    rw [h.symm (circle x z t), circle,h.add,h.smul,h.smul,map_add,map_mul,map_mul,
      Complex.conj_ofReal,Complex.conj_ofReal,← h.symm,← h.symm]
    simp only [h.add,h.smul]
  have hc := (Real.hasDerivAt_cos 0).ofReal_comp
  have hs := (Real.hasDerivAt_sin 0).ofReal_comp
  simp_rw [eq]
  simpa [h.symm x z, Pi.mul_def] using!
    (hc.mul ((hc.mul_const (F x x)).add (hs.mul_const (F x z)))).add
      (hs.mul ((hc.mul_const (F z x)).add (hs.mul_const (F z z))))

def vary (u : ι → H) (i : ι) (z : H) (t : ℝ) :=
  Function.update u i (circle (u i) z t)

omit [Fintype ι] in
theorem rotation {u : ι → H} (hu : Orthonormal ℂ u) (i : ι) {z : H}
    (hz : ∀ j, ⟪u j,z⟫_ℂ = 0) (hn : ‖z‖ = 1) (t : ℝ) :
    Orthonormal ℂ (vary u i z t) := by
  have hz' (j) : ⟪z,u j⟫_ℂ = 0 := by rw [← inner_conj_symm,hz,map_zero]
  have norm : (Real.cos t : ℂ)^2 + (Real.sin t : ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  rw [orthonormal_iff_ite]
  intro j k
  by_cases hj : j = i <;> by_cases hk : k = i
  · subst j k
    simp only [vary,Function.update_self,circle,if_true]
    rw [inner_add_left,inner_add_right,inner_add_right]
    simp only [inner_smul_left,inner_smul_right,hz,hz',Complex.conj_ofReal]
    simp only [inner_self_eq_norm_sq_to_K,hu.norm_eq_one,hn]
    simpa only [RCLike.ofReal_one,one_pow,mul_one,mul_zero,zero_add,add_zero,← sq] using norm
  · subst j
    simp [vary,circle,hk,Ne.symm hk,inner_add_left,inner_smul_left,hz',hu.inner_eq_zero (Ne.symm hk)]
  · subst k
    simp [vary,circle,hj,inner_add_right,inner_smul_right,hz,hu.inner_eq_zero hj]
  · simpa [vary,hj,hk] using (orthonormal_iff_ite.mp hu j k)

def Stationary (E : (ι → H) → ℂ) (u : ι → H) :=
  ∀ p : ℝ → ι → H, p 0 = u → (∀ t, Orthonormal ℂ (p t)) →
    (∀ j, DifferentiableAt ℝ (fun t => p t j) 0) →
    HasDerivAt (fun t => E (p t)) 0 0

theorem variation {u : ι → H} (hu : Orthonormal ℂ u) (i : ι)
    {E : (ι → H) → ℂ} (stat : Stationary E u) {F : H → H → ℂ} (h : Herm F)
    (change : ∃ c, ∀ x, E (Function.update u i x) = c + F x x)
    {z : H} (hz : ∀ j, ⟪u j,z⟫_ℂ = 0) : F (u i) z = 0 := by
  obtain ⟨c,hc⟩ := change
  have aux (y : H) (hy : ∀ j, ⟪u j,y⟫_ℂ = 0) (hn : ‖y‖ = 1) :
      F (u i) y + conj (F (u i) y) = 0 := by
    have hd (j : ι) : DifferentiableAt ℝ (fun t => vary u i y t j) 0 := by
      by_cases hj : j = i
      · subst j
        simp only [vary,Function.update_self,circle]
        fun_prop
      · simp only [vary,Function.update_of_ne hj]
        exact differentiableAt_const _
    have e := stat (vary u i y) (by simp [vary,circle]) (rotation hu i hy hn) hd
    simp only [vary,hc] at e
    exact ((derivative h (u i) y).const_add c).unique e
  by_cases hn : z = 0
  · subst z
    simpa using h.smul (u i) 0 0
  let y := ((‖z‖:ℂ)⁻¹) • z
  have ny : ‖y‖ = 1 := by simp [y,norm_smul,hn]
  have oy (j) : ⟪u j,y⟫_ℂ = 0 := by simp [y,hz]
  have a := congrArg Complex.re (aux y oy ny)
  have b := congrArg Complex.re (aux (I • y)
    (fun j => by simp [oy]) (by simp [norm_smul,ny]))
  simp [h.smul] at a b
  have zero : F (u i) y = 0 := Complex.ext (by simp; linarith) (by simp; linarith)
  rw [show z = (‖z‖:ℂ) • y by simp [y,smul_smul,hn], h.smul,zero,mul_zero]

theorem weak_eq {u : ι → H} (hu : Orthonormal ℂ u) {F : H → H → ℂ}
    (h : Herm F) (i : ι) (hz : ∀ z, (∀ j, ⟪u j,z⟫_ℂ = 0) → F (u i) z = 0)
    (v : H) : F (u i) v = ∑ j, ⟪u j,v⟫_ℂ * F (u i) (u j) := by
  let p := fun j => ⟪u j,v⟫_ℂ • u j
  have ho (j) : ⟪u j,v - ∑ k, p k⟫_ℂ = 0 := by
    simp [p,orthonormal_iff_ite.mp hu]
  let L : H →ₗ[ℂ] ℂ := { toFun := F (u i), map_add' := h.add _, map_smul' := fun c y => h.smul _ y c }
  have e : L (v - ∑ k, p k) = 0 := hz _ ho
  rw [map_sub,map_sum,sub_eq_zero] at e
  simpa [L,p,h.smul] using e
end
end FromAxioms.OrbitalVariation
