import math.BMNFourProjection
import math.BMNThreeRobust

/-!
# A fourth-order comparison with actual energies in the full cyclic spectrum
-/
namespace Theory.PlaneWave.FourLoop
noncomputable section
set_option autoImplicit false

open Matrix ThreeLoop FullTrace Filter Topology
variable {J n : ℕ} {H : Model J} {f : ℝ → ℝ}

def shifted (H : Model J) (f : ℝ → ℝ) (g : ℝ) :=
  H.regular (factor J*g) - (f g/(factor J*g)) • (1 : Operator J)

theorem to_zero (J : ℕ) : Tendsto (fun g => factor J*g) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa using (show Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0)
    from nhdsWithin_le_nhds).const_mul (factor J)

theorem shifted_limit (hJ : 2 ≤ J) (hf : Path H.Occurs J n f) :
    Tendsto (shifted H f) (𝓝[>] 0)
      (𝓝 (first J - eigen (angle J n) • (1 : Operator J))) := by
  have a := hf.2.div_const (factor J)
  rw [← Comparison.factor_eigen,mul_div_cancel_left₀ _ (factor_pos (by omega)).ne'] at a
  have p := ((H.regular_cont.tendsto 0).comp (to_zero J)).sub
    (a.smul (tendsto_const_nhds (x := (1 : Operator J))))
  rw [show H.regular 0 = first J by simp [Model.regular]] at p
  exact p.congr fun g => by simp only [Function.comp_apply,shifted,
    div_div,mul_comm (factor J) g]

theorem shifted_singular (hJ : 2 ≤ J) {g : ℝ} (hg : 0 < g) (h : H.Occurs g (f g)) :
    (compress (shifted H f g)).det = 0 := by
  obtain ⟨u,nu,ev,e⟩ := h
  apply singular hJ nu ev
  have n := mul_ne_zero (factor_pos (by omega : 0 < J)).ne' hg.ne'
  rw [Model.total,smul_mulVec] at e
  rw [shifted,sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero]
  apply smul_right_injective _ n
  dsimp only
  rw [e,smul_smul,mul_div_cancel₀ _ n]

/-- Compare a trial level with every actual branch of the prescribed slope.
The residual is measured in powers of the microscopic variable t. -/
theorem comparison (hJ : 2 ≤ J) (h : 2*n ≤ J) (hf : Path H.Occurs J n f)
    {u v : ℝ → Line J} {r : Line J} {b : ℝ → ℝ}
    (a : Tendsto u (𝓝[>] 0) (𝓝 (standing J (angle J n))))
    (z : Tendsto v (𝓝[>] 0) (𝓝 r))
    (e : ∀ᶠ g in 𝓝[>] (0:ℝ), EvenLine (u g) ∧
      H.total (factor J*g) *ᵥ u g - b g • u g = (factor J*g)^4 • v g) :
    let w := standing J (angle J n)
    Tendsto (fun g => (f g-b g)/g^4) (𝓝[>] 0) (𝓝 (factor J^4*((w ⬝ᵥ r)/(w ⬝ᵥ w)))) := by
  have p := line_ratio hJ (⟨n,by omega⟩ : Index J) (l := fun g => (factor J*g)^3)
    (q := fun g => (f g-b g)/(factor J*g)) (shifted_limit hJ hf) a z
  have s := factor_pos (show 0 < J by omega)
  specialize p (by
    filter_upwards [e,hf.1,self_mem_nhdsWithin] with g eg hg gp
    change 0 < g at gp
    have t := (mul_pos s gp).ne'
    refine ⟨shifted_singular hJ gp hg,pow_ne_zero 3 t,eg.1,?_⟩
    have m := eg.2
    rw [Model.total,smul_mulVec,sub_eq_iff_eq_add] at m
    apply smul_right_injective _ t
    dsimp only
    rw [shifted,sub_mulVec,smul_mulVec,one_mulVec,smul_sub,smul_sub,m,
      smul_smul _ (f g / _),mul_div_cancel₀ _ t,smul_smul _ ((f g - b g) / _),mul_div_cancel₀ _ t]
    module)
  apply (p.const_mul (factor J^4)).congr'
  filter_upwards [self_mem_nhdsWithin] with g hg
  change 0 < g at hg
  field_simp

end
end Theory.PlaneWave.FourLoop
