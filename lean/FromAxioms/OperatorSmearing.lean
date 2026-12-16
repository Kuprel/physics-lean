import FromAxioms.ReplicaRemainder

/-!
# Operator-valued angular smearings on the auxiliary Hilbert space

The angular Fourier mode is a matrix element of a single vector
integral. Bessel's inequality bounds every partial row by the integral
of the operator norm, uniformly in the dimension of the auxiliary
space. Neither finite rank nor a Hilbert–Schmidt bound is needed.
-/
namespace FromAxioms.NullEntropy
open MeasureTheory Filter Real Set Topology
open scoped ComplexConjugate
noncomputable section

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {v : ι → H} {A : ℝ × ℝ → (H →L[ℂ] H)} {μ : Measure ℝ}

def angles : Measure ℝ := volume.restrict (Ioc (-π) π)

instance : IsFiniteMeasure angles := by unfold angles; infer_instance

def entry (v : ι → H) (A : ℝ × ℝ → (H →L[ℂ] H)) (i j : ι) (r θ : ℝ) :=
  inner ℂ (v j) (A (r,θ) (v i))

theorem entry_reflect (v : ι → H)
    (h : ∀ r θ, A (r,-θ) = ContinuousLinearMap.adjoint (A (r,θ))) (i j : ι) (r θ : ℝ) :
    entry v A j i r (-θ) = conj (entry v A i j r θ) := by
  rw [entry,entry,h,ContinuousLinearMap.adjoint_inner_right,inner_conj_symm]

def vector (A : ℝ × ℝ → (H →L[ℂ] H)) (x : H) (p : ℝ × ℝ) :=
  phase (2*p.2) • A p x

theorem vector_integrable (h : Integrable A (μ.prod angles)) (x : H) :
    Integrable (vector A x) (μ.prod angles) := by
  have hp : Continuous (fun p : ℝ × ℝ => phase (2*p.2)) := by unfold phase; fun_prop
  refine ((ContinuousLinearMap.apply ℂ H x).integrable_comp h).bdd_smul
    1 hp.aestronglyMeasurable (.of_forall fun p => ?_)
  simp only [phase,Complex.norm_exp_ofReal_mul_I,le_rfl]

theorem mode_integrable (h : Integrable A (μ.prod angles)) (v : ι → H) (i j : ι) :
    Integrable (fun r => ‖mode (entry v A i j) r‖) μ := by
  simpa only [mode,entry,intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos]),
    vector,inner_smul_right,angles] using!
    ((vector_integrable h (v i)).const_inner (𝕜:=ℂ) (v j)).integral_prod_left.norm

def envelope (A : ℝ × ℝ → (H →L[ℂ] H)) (r : ℝ) := ∫ θ, ‖A (r,θ)‖ ∂angles

variable [SFinite μ]

theorem mode_row (hv : Orthonormal ℂ v) (h : Integrable A (μ.prod angles))
    (i : ι) (s : Finset ι) :
    ∀ᵐ r ∂μ, √(∑ j ∈ s, ‖mode (entry v A i j) r‖^2) ≤ envelope A r := by
  filter_upwards [(vector_integrable h (v i)).prod_right_ae,h.norm.prod_right_ae] with r hr ha
  let x := ∫ θ, vector A (v i) (r,θ) ∂angles
  have he (j : ι) : mode (entry v A i j) r = inner ℂ (v j) x := by
    rw [mode,intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos])]
    simpa only [vector,inner_smul_right,entry,angles,x] using!
      (integral_inner (𝕜:=ℂ) hr (v j))
  have hb : ‖x‖ ≤ envelope A r := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono hr.norm ha fun θ => ?_)
    simpa only [vector,phase,norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul,
      hv.norm_eq_one,mul_one] using! (A (r,θ)).le_opNorm (v i)
  simp_rw [he]
  exact (sqrt_le_iff.mpr ⟨norm_nonneg _,hv.sum_inner_products_le x⟩).trans hb

theorem operator_sum {K : ι → ℝ} (hz : Summable (weight K)) (hv : Orthonormal ℂ v)
    (h : Integrable A (μ.prod angles))
    (ha : ∀ r θ, A (r,-θ) = ContinuousLinearMap.adjoint (A (r,θ))) :
    Summable (term μ K (entry v A)) :=
  summable_kernel hz (entry_reflect v ha) (mode_integrable h v)
    h.norm.integral_prod_left (mode_row hv h)

theorem operator_bound {K : ι → ℝ} (hz : Summable (weight K)) (hv : Orthonormal ℂ v)
    (h : Integrable A (μ.prod angles))
    (ha : ∀ r θ, A (r,-θ) = ContinuousLinearMap.adjoint (A (r,θ)))
    {F V : ℝ → ℝ} (T S₂ : ℝ → ℝ) (ℏ E : ℝ)
    (localEnergy : Tendsto T (𝓝[>] 0) (𝓝 E))
    (even : ∀ᶠ t in 𝓝 (0:ℝ), F (-t) = F t) (base : F 0 = 0)
    (hd : ∀ᶠ t in 𝓝 0, HasDerivAt F (V t) t)
    (kernel : HasDerivAt V (2*∑' p, term μ K (entry v A) p) 0)
    (split : ∀ᶠ a in 𝓝[>] (0:ℝ), S₂ a = a*(2*π*T a/ℏ) + F (√a)) :
    ∃ L ≤ 2*π*E/ℏ, Tendsto (fun a => S₂ a/a) (𝓝[>] 0) (𝓝 L) :=
  amplitude_bound μ hz (entry_reflect v ha) (mode_integrable h v)
    h.norm.integral_prod_left (mode_row hv h) T S₂ ℏ E localEnergy even base hd kernel split

end
end FromAxioms.NullEntropy
