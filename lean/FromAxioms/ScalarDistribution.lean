import FromAxioms.PoleMajorant

/-!
# The four-momentum Feynman distribution

The regulated pairings converge for joint Schwartz tests, including
tests meeting the vertex of the massless cone. The limit is a continuous
linear functional. Its value is the absolutely convergent spatial
integral of the energy boundary values.
-/
namespace FromAxioms.ScalarDistribution
noncomputable section
open MeasureTheory Filter Set Topology PoleMajorant EnergySlice MomentumEndpoint FreePropagators

theorem measurable (m ε : ℝ) (f : Joint) :
    AEStronglyMeasurable (regular m ε f) volume := by
  have hm : Measurable (fun z : Mom => TimeOrdered.scalar (energy m z.1) ε z.2 * f z) := by
    have hc := f.continuous.measurable
    unfold TimeOrdered.scalar TimeOrdered.z
    fun_prop
  exact (hm.aestronglyMeasurable (μ := volume.prod volume)).integral_prod_right'

theorem fiber_limit (m : ℝ) (f : Joint) :
    ∀ᵐ k, Tendsto (fun ε => regular m ε f k) (𝓝[>] 0) (𝓝 (shell m f k)) := by
  filter_upwards [positive m] with k hk
  exact TimeOrdered.limit hk (atK k f)

theorem shell_bound :
    ∃ S : Finset (ℕ × ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Joint, ∀ m : ℝ,
    ∀ᵐ k, ‖shell m f k‖ ≤ major k * (C * S.sup (schwartzSeminormFamily ℂ Mom ℂ) f) := by
  obtain ⟨S,C,hC,h⟩ := majorant
  obtain ⟨u,hu⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  refine ⟨S,C,hC,fun f m => ?_⟩
  have ha : ∀ᵐ k, ∀ n : ℕ, 0 < u n → ‖regular m (u n) f k‖ ≤
      major k * (C * S.sup (schwartzSeminormFamily ℂ Mom ℂ) f) := by
    rw [ae_all_iff]
    intro n
    by_cases hp : 0 < u n
    · exact (h f m _ hp).mono fun _ hi _ => hi
    · simp [hp]
  filter_upwards [ha,fiber_limit m f] with k hk ht
  exact le_of_tendsto (ht.comp hu).norm ((tendsto_nhdsWithin_iff.mp hu).2.mono hk)

theorem summable_shell (m : ℝ) (f : Joint) : Integrable (shell m f) := by
  obtain ⟨S,C,_,h⟩ := shell_bound
  exact (endpoint.mul_const _).mono' (aestronglyMeasurable_of_tendsto_ae _
    (fun ε => measurable m ε f) (fiber_limit m f)) (h f m)

def scalar (m : ℝ) : Joint →L[ℂ] ℂ := by
  refine SchwartzMap.mkCLMtoNormedSpace (fun f => ∫ k, shell m f k) ?_ ?_ ?_
  · intro f g
    simp only [shell,map_add]
    exact integral_add (summable_shell m f) (summable_shell m g)
  · intro a f
    simp only [shell,map_smul]
    exact integral_smul _ _
  · obtain ⟨S,C,hC,h⟩ := shell_bound
    refine ⟨S,(∫ k, major k) * C,
      mul_nonneg (integral_nonneg major_nonneg) hC, fun f => ?_⟩
    refine (norm_integral_le_of_norm_le (endpoint.mul_const _) (h f m)).trans_eq ?_
    rw [integral_mul_const,mul_assoc]

theorem scalar_apply (m : ℝ) (f : Joint) : scalar m f = ∫ k, shell m f k := rfl

theorem separate_limit (m : ℝ) (f : Joint) :
    Tendsto (fun ε => ∫ k, regular m ε f k) (𝓝[>] 0) (𝓝 (scalar m f)) := by
  obtain ⟨S,C,_,h⟩ := majorant
  exact tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall
    fun ε => measurable m ε f) (eventually_mem_nhdsWithin.mono (fun ε hε => h f m ε hε))
    (endpoint.mul_const _) (fiber_limit m f)

def kernel (m ε : ℝ) (z : Mom) := TimeOrdered.scalar (energy m z.1) ε z.2

theorem regular_integrable (m : ℝ) {ε : ℝ} (he : 0 < ε) (f : Joint) :
    Integrable (fun z => kernel m ε z * f z) := by
  refine ((f.integrable (μ := volume.prod volume)).norm.const_mul (ε * ε)⁻¹).mono' ?_ (ae_of_all _ fun z => ?_)
  · apply Measurable.aestronglyMeasurable
    have hc := f.continuous.measurable
    unfold kernel TimeOrdered.scalar TimeOrdered.z
    fun_prop
  · rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [kernel,TimeOrdered.scalar,one_div,norm_inv,sq_sub_sq,norm_mul]
    apply inv_anti₀ (by positivity)
    have hs (a b : ℝ) : ε ≤ ‖TimeOrdered.z a ε - b‖ := by
      simpa [TimeOrdered.z,abs_of_pos he] using Complex.abs_im_le_norm (TimeOrdered.z a ε - b)
    have ha (a b : ℝ) : ε ≤ ‖TimeOrdered.z a ε + b‖ := by simpa using hs a (-b)
    exact mul_le_mul (ha _ _) (hs _ _) he.le (norm_nonneg _)

theorem limit (m : ℝ) (f : Joint) :
    Tendsto (fun ε => ∫ z, kernel m ε z * f z) (𝓝[>] 0) (𝓝 (scalar m f)) := by
  refine (separate_limit m f).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_prod _ (regular_integrable m hε f)).symm

end
end FromAxioms.ScalarDistribution
