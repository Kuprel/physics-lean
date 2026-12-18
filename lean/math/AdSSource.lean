import math.AdSFlux

/-!
# The standard scalar source in the generating functional

The semiclassical dictionary identifies the boundary log partition function
with minus the renormalized Dirichlet action. It is a physical input.
The variation follows from the flux limit and reciprocity of the free
response. Dilation of the bulk field fixes the two complementary weights.
-/
namespace Theory.AdSFlux
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d Δ : ℝ} {R : E →ₗ[ℝ] E}

def gaussian (κ : ℝ) (R : E →ₗ[ℝ] E) (J : E) := κ / 2 * ⟪J,R J⟫_ℝ

theorem variation (κ : ℝ) (hR : R.IsSymmetric) (J K : E) :
    HasDerivAt (fun t : ℝ => gaussian κ R (J + t • K)) (κ * ⟪K,R J⟫_ℝ) 0 := by
  have left : HasDerivAt (fun t : ℝ => J + t • K) K 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const K).const_add J
  have right : HasDerivAt (fun t : ℝ => R (J + t • K)) (R K) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (R K)).const_add (R J)
  apply ((left.inner ℝ right).const_mul (κ/2)).congr_deriv
  rw [zero_smul,add_zero,← hR J K, real_inner_comm (R J)]
  ring

/-- The radial remainder is allowed to depend on the source. -/
structure Profiles (R : E →ₗ[ℝ] E) where
  v : E → ℝ → E
  limit : ∀ J, Tendsto (v J) (𝓝[>] 0) (𝓝 (R J))
  diff : ∀ J, ∀ᶠ z in 𝓝[>] 0, DifferentiableAt ℝ (v J) z
  regular : ∀ J, Tendsto (fun z => z • deriv (v J) z) (𝓝[>] 0) (𝓝 0)

def Dirichlet (d Δ : ℝ) (p : Profiles R) (W : E → ℝ) :=
  ∀ J, Tendsto (cutoff d (d-Δ) (field (d-Δ) Δ J (p.v J))) (𝓝[>] 0) (𝓝 (-W J))

theorem source (h : d-Δ < Δ) (hR : R.IsSymmetric) (p : Profiles R) {W : E → ℝ}
    (hW : Dirichlet d Δ p W) (J K : E) :
    Tendsto (fun z => z^(-(d-Δ)) • field (d-Δ) Δ J (p.v J) z) (𝓝[>] 0) (𝓝 J) ∧
    W J = (2*Δ-d)/2 * ⟪J,R J⟫_ℝ ∧
    HasDerivAt (fun t : ℝ => W (J + t • K)) ((2*Δ-d) * ⟪K,R J⟫_ℝ) 0 := by
  have he : W = gaussian (2*Δ-d) R := by
    funext A
    have hz := tendsto_nhds_unique (hW A)
      (on_shell h A (p.limit A) (p.diff A) (p.regular A))
    rw [neg_mul,neg_inj] at hz
    exact hz
  rw [he]
  exact ⟨leading h J (p.limit J),rfl,variation _ hR J K⟩

theorem standard_source {μ : ℝ} (h : -(d^2)/4 < μ) (hR : R.IsSymmetric)
    (p : Profiles R) {W : E → ℝ} (hW : Dirichlet d (AdSScalar.upper d μ) p W) (J K : E) :
    let Δ := AdSScalar.upper d μ
    Δ*(Δ-d) = μ ∧ Tendsto (fun z => z^(-(d-Δ)) • field (d-Δ) Δ J (p.v J) z)
      (𝓝[>] 0) (𝓝 J) ∧
    HasDerivAt (fun t : ℝ => W (J + t • K)) ((2*Δ-d) * ⟪K,R J⟫_ℝ) 0 := by
  have hu : d - AdSScalar.upper d μ < AdSScalar.upper d μ := by
    unfold AdSScalar.upper
    linarith [Real.sqrt_pos.mpr (show 0 < d^2/4+μ by linarith)]
  have hv := source hu hR p hW J K
  exact ⟨(AdSScalar.dimension_roots _ _ _ h.le).mpr (Or.inr rfl),hv.1,hv.2.2⟩

theorem scale_bulk {r z : ℝ} (hr : 0 < r) (hz : 0 < z) (d Δ : ℝ)
    (J : E) (v : ℝ → E) :
    field (d-Δ) Δ J v (z/r) =
      field (d-Δ) Δ (r^(Δ-d) • J) (fun w => r^(-Δ) • v (w/r)) z := by
  unfold field
  rw [Real.div_rpow hz.le hr.le,Real.div_rpow hz.le hr.le,smul_smul,smul_smul,
    ← neg_sub d Δ,Real.rpow_neg hr.le,Real.rpow_neg hr.le,div_eq_mul_inv,div_eq_mul_inv]

/-- The dual dimension also follows from the invariant integrated coupling. -/
theorem scale_pair {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsAddHaarMeasure] (J O : X → ℝ) {r : ℝ} (hr : 0 < r) (Δ : ℝ) :
    (∫ x, (r^(Δ - Module.finrank ℝ X) * J (r⁻¹ • x)) *
      (r^(-Δ) * O (r⁻¹ • x)) ∂μ) = ∫ x, J x * O x ∂μ := by
  let d := Module.finrank ℝ X
  have he : r^(Δ-(d:ℝ)) * r^(-Δ) = (r^d)⁻¹ := by
    rw [← Real.rpow_add hr,show Δ-(d:ℝ) + -Δ = -(d:ℝ) by ring,
      Real.rpow_neg hr.le,Real.rpow_natCast]
  unfold d at he
  simp_rw [mul_mul_mul_comm (r^(Δ - Module.finrank ℝ X)) _ (r^(-Δ)), he]
  rw [integral_const_mul, μ.integral_comp_inv_smul (fun x => J x * O x) r,
    smul_eq_mul,abs_of_pos (by positivity),inv_mul_cancel_left₀ (by positivity)]

end
end Theory.AdSFlux
