import math.EventCone
import math.EventSignature

/-!
# The cone form on observable velocities

For finite rank data, differentiating the profile needs only pointwise
limits. The ambient form restricts to the intrinsic metric at every
regular event. No joint smoothness or existence of charts is needed
for the limit along a single path.
-/

namespace Theory.EventGeometry.Cone
noncomputable section
open Filter Topology Set Module

variable {E : Type*} {D : Table E} {p : E}
  (b : Balanced D) (h : FiniteRank D)

include h in
theorem continuous_form (B : LinearMap.BilinForm ℝ (profiles D)) :
    Continuous (fun z : profiles D × profiles D => B z.1 z.2) := by
  let _ : FiniteDimensional ℝ (profiles D) := h
  let e := finBasis ℝ (profiles D)
  have eq (z : profiles D × profiles D) :
      B z.1 z.2 = ∑ i, e.coord i z.1 * B (e i) z.2 := by
    have t := congrArg (fun u => B u z.2) (e.sum_repr z.1)
    simpa only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] using! t.symm
  simp_rw [eq]
  exact continuous_finsetSum _ fun i _ =>
    ((e.coord i).continuous_of_finiteDimensional.comp continuous_fst).mul
      ((B (e i)).continuous_of_finiteDimensional.comp continuous_snd)

def sampleRate (D : Table E) (p : E) : (Signal D p → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun v x := v (reading D p x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def slope (c : Path D p) (t : ℝ) : profiles D :=
  t⁻¹ • (point D (c.run t) - point D p)

include b in
theorem limit (c : Path D p) : Tendsto (fun t => (slope c t).val) (𝓝[≠] 0)
    (𝓝 (sampleRate D p c.rates)) := by
  apply tendsto_pi_nhds.mpr
  intro x
  have d := ((c.plot x).differentiableAt (by simp)).hasDerivAt.tendsto_slope_zero
  simp only [zero_add,c.through] at d
  change Tendsto (fun t => t⁻¹ • (D x (c.run t) - D x p)) _ _
  simp_rw [b.symm x]
  exact d

include b h in
theorem mem (v : Tangent D p) : sampleRate D p v.val ∈ profiles D := by
  let _ : FiniteDimensional ℝ (profiles D) := h
  have e : directions D p ≤ (profiles D).comap (sampleRate D p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c,rfl⟩
    exact (profiles D).isClosed_of_finiteDimensional.mem_of_tendsto (limit b c)
      (Eventually.of_forall fun t => (slope c t).property)
  exact e v.property

def lift (p : E) : Tangent D p →ₗ[ℝ] (profiles D) :=
  ((sampleRate D p).comp (directions D p).subtype).codRestrict _ (mem b h)

theorem lift_value (v : Tangent D p) (x : E) : (lift b h p v).val x = v.val (reading D p x) := rfl

theorem velocity_limit (c : Path D p) : Tendsto (slope c) (𝓝[≠] 0)
    (𝓝 (lift b h p c.velocity)) := tendsto_subtype_rng.mpr (limit b c)

theorem quadratic_limit (c : Path D p) :
    Tendsto (fun t => D (c.run t) p / t^2) (𝓝[≠] 0)
      (𝓝 (form b (lift b h p c.velocity) (lift b h p c.velocity))) := by
  have t := velocity_limit b h c
  apply ((continuous_form h (form b)).continuousAt.tendsto.comp (t.prodMk_nhds t)).congr'
  filter_upwards with a
  simp only [Function.comp_apply,slope,map_smul,LinearMap.smul_apply,smul_eq_mul,separation]
  ring

theorem isometry (r : Regular D p) (v : Tangent D p) :
    r.square v = form b (lift b h p v) (lift b h p v) := by
  obtain ⟨c,rfl,k⟩ := r.measured v
  exact tendsto_nhds_unique k (quadratic_limit b h c)

theorem pair_eq (r : Regular D p) (v w : Tangent D p) :
    r.pair v w = form b (lift b h p v) (lift b h p w) := by
  rw [Regular.pair,isometry b h,isometry b h,isometry b h]
  simp only [map_add,LinearMap.add_apply,(symm b).eq (lift b h p w) (lift b h p v)]
  ring

theorem injective (g : Metric D p) : Function.Injective (lift b h p) := by
  obtain ⟨r,G,⟨_,nd,e⟩,_⟩ := g
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro v hv
  apply nd.1
  intro w
  rw [e,pair_eq b h,hv,map_zero]
  rfl

theorem orthogonal (r : Regular D p) (v : Tangent D p) : form b (lift b h p v) (point D p) = 0 := by
  obtain ⟨c,rfl,a⟩ := r.measured v
  have e : Tendsto (fun t => D (c.run t) p / t) (𝓝[≠] 0) (𝓝 0) := by
    have k := a.mul (show Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
    rw [mul_zero] at k
    apply k.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ne : t ≠ 0 := ht
    field_simp
  have d := ((c.plot p).differentiableAt (by simp)).hasDerivAt.tendsto_slope_zero
  simp only [zero_add,c.through,b.zero,sub_zero,smul_eq_mul,← div_eq_inv_mul] at d
  rw [apply_point,lift_value]
  have z : c.velocity.val (reading D p p) = 0 := tendsto_nhds_unique d e
  rw [z,neg_zero,zero_div]

end
end Theory.EventGeometry.Cone
