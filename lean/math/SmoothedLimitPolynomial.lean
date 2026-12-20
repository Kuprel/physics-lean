import math.SmoothedLimitBand

/-!
# Polynomials in the step that vanish to a prescribed order at infinite energy

Every continuous function on the spectral band that vanishes at zero is a uniform
limit of polynomials divisible by any fixed power of the coordinate. The
approximation does not depend on the operator to which it is applied.
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open Complex Polynomial

/-- A complex polynomial in the band coordinate. -/
def poly (q : ℂ[X]) : ComplexBand := aeval (lift coord) q

theorem lift_coord_apply (z : Band) : lift coord z = (z.val : ℂ) := rfl

theorem star_coord : star (lift coord) = lift coord := by
  ext z
  change (starRingEnd ℂ) (lift coord z) = lift coord z
  rw [lift_coord_apply, conj_ofReal]

theorem coord_norm : ‖lift coord‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun z => ?_
  rw [lift_coord_apply, norm_real, Real.norm_eq_abs, abs_of_nonneg z.property.1]
  exact z.property.2

theorem coord_pow_norm (k : ℕ) : ‖lift coord ^ k‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun z => ?_
  change ‖(z.val : ℂ) ^ k‖ ≤ 1
  rw [norm_pow, norm_real, Real.norm_eq_abs, abs_of_nonneg z.property.1]
  exact pow_le_one₀ z.property.1 z.property.2

theorem poly_dense (f : ComplexBand) {ε : ℝ} (hε : 0 < ε) : ∃ q : ℂ[X], ‖f - poly q‖ < ε := by
  let A : StarSubalgebra ℂ ComplexBand := StarAlgebra.adjoin ℂ {lift coord}
  have sep : A.SeparatesPoints := by
    intro x y h
    refine ⟨_, ⟨lift coord, StarAlgebra.subset_adjoin ℂ _ (Set.mem_singleton _), rfl⟩, ?_⟩
    intro e
    apply h
    apply Subtype.ext
    simpa only [lift_coord_apply, ofReal_inj] using e
  have top := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A sep
  have mem : f ∈ closure (A : Set ComplexBand) := by
    rw [← StarSubalgebra.topologicalClosure_coe, top]
    trivial
  obtain ⟨g, hg, d⟩ := Metric.mem_closure_iff.mp mem ε hε
  have e : A.toSubalgebra = (aeval (R := ℂ) (lift coord)).range := by
    rw [StarAlgebra.adjoin_toSubalgebra, Set.star_singleton, star_coord, Set.union_self]
    exact Algebra.adjoin_singleton_eq_range_aeval ℂ (lift coord)
  have hg' : g ∈ (aeval (R := ℂ) (lift coord)).range := by
    rw [← e]
    exact hg
  obtain ⟨q, rfl⟩ := hg'
  exact ⟨q, by rwa [dist_eq_norm] at d⟩

/-- Divide by a power of the coordinate away from zero. -/
def divided (f : ComplexBand) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) : ComplexBand :=
  ⟨fun z => f z / ((max z.val δ : ℝ) : ℂ) ^ k, by
    refine f.continuous.div ((continuous_ofReal.comp
      (continuous_subtype_val.max continuous_const)).pow k) fun z => ?_
    exact pow_ne_zero _ (ofReal_ne_zero.mpr (lt_max_of_lt_right hδ).ne')⟩

theorem vanishing_approx (f : ComplexBand) (h0 : f 0 = 0) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℂ[X], ‖f - poly q * lift coord ^ k‖ ≤ ε := by
  obtain ⟨δ, hδ, hf⟩ := Metric.continuous_iff.mp f.continuous 0 (ε/2) (half_pos hε)
  obtain ⟨q, hq⟩ := poly_dense (divided f k hδ) (half_pos hε)
  refine ⟨q, ?_⟩
  have near : ‖f - divided f k hδ * lift coord ^ k‖ ≤ ε/2 := by
    refine (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun z => ?_
    change ‖f z - f z / ((max z.val δ : ℝ) : ℂ) ^ k * (z.val : ℂ) ^ k‖ ≤ ε/2
    rcases le_or_gt δ z.val with h|h
    · rw [max_eq_left h]
      have : ((z.val : ℝ) : ℂ) ^ k ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.mpr (hδ.trans_le h).ne')
      rw [div_mul_cancel₀ _ this, sub_self, norm_zero]
      exact (half_pos hε).le
    · rw [max_eq_right h.le]
      have d : dist z 0 < δ := by
        rw [Subtype.dist_eq]
        simpa [Real.dist_eq, abs_of_nonneg z.property.1] using h
      have b := (hf z d).le
      rw [dist_eq_norm, h0, sub_zero] at b
      have r : f z - f z / (δ : ℂ) ^ k * (z.val : ℂ) ^ k =
          f z * (1 - ((z.val / δ : ℝ) : ℂ) ^ k) := by
        rw [ofReal_div, div_pow]
        ring
      rw [r, norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg (f z)) ?_).trans b
      have c : (1 - ((z.val / δ : ℝ) : ℂ) ^ k) = ((1 - (z.val / δ) ^ k : ℝ) : ℂ) := by
        push_cast
        ring
      rw [c, norm_real, Real.norm_eq_abs]
      have p0 : 0 ≤ (z.val / δ) ^ k := pow_nonneg (div_nonneg z.property.1 hδ.le) k
      have p1 : (z.val / δ) ^ k ≤ 1 :=
        pow_le_one₀ (div_nonneg z.property.1 hδ.le) ((div_le_one hδ).mpr h.le)
      rw [abs_of_nonneg (by linarith)]
      linarith
  have far : ‖(divided f k hδ - poly q) * lift coord ^ k‖ ≤ ε/2 := by
    refine (norm_mul_le _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) (coord_pow_norm k)).trans hq.le
  calc ‖f - poly q * lift coord ^ k‖
      = ‖(f - divided f k hδ * lift coord ^ k) + (divided f k hδ - poly q) * lift coord ^ k‖ := by
        congr 1
        ring
    _ ≤ ε/2 + ε/2 := (norm_add_le _ _).trans (add_le_add near far)
    _ = ε := add_halves ε

namespace Sample
variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (M : Sample X E)

theorem aeval_step (q : ℂ[X]) : aeval M.T q = M.cc (poly q) := by
  rw [poly, ← M.cc_coord]
  exact aeval_algHom_apply M.cc.toAlgHom (lift coord) q

omit [CompleteSpace E] in
theorem step_le (x : E) : ‖M.T x‖ ≤ ‖x‖ :=
  (M.T.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right M.bound (norm_nonneg x))

end Sample

end
end Theory.EuclideanWord
