import FromAxioms.PhotonBounds

/-!
# Matching the normalized operator expansion

The quadratic kinetic energy of the transverse degrees of freedom
sets the range of the mixing. The normalized coefficient bound supplies
the hypothesis of the general derivative estimate. At zero momentum
the scaling limit fixes the leading operator uniquely.
-/
namespace FromAxioms.PhotonOperators
noncomputable section
open Forces MassiveResponse PhotonAction PhotonElimination PhotonExpansion
  PhotonBounds DerivativeExpansion Filter Topology

def positiveKinetic (g : ℝ) : Prop :=
  ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < x^2 + 2 * g * x * y + y^2

theorem stable (g : ℝ) : positiveKinetic g ↔ |g| < 1 := by
  constructor
  · intro h
    rw [abs_lt]
    constructor
    · linarith [h 1 1 (Or.inl one_ne_zero)]
    · linarith [h 1 (-1) (Or.inl one_ne_zero)]
  · intro h x y hxy
    by_cases hy : y = 0
    · have hx := hxy.resolve_right (not_not.mpr hy)
      simpa [hy] using sq_pos_of_ne_zero hx
    have hg : 0 < 1 - g^2 := by nlinarith [sq_abs g, abs_nonneg g]
    nlinarith only [sq_nonneg (x + g*y), mul_pos hg (sq_pos_of_ne_zero hy)]

theorem small_momentum {M : ℝ} (hM : 0 < M) (g : ℝ) (k A : Vec) :
    Tendsto (fun t : ℝ => (t^2)⁻¹ • effective M g (t • k) A) (𝓝[≠] 0) (𝓝 (leading k A)) := by
  let f := fun t : ℝ => (1 - g^2 * ksq (t • k) / (M^2 + ksq (t • k))) • leading k A
  have h0 : ksq (0 : Vec) = 0 := by simp [ksq]
  have hd : M^2 + ksq ((0 : ℝ) • k) ≠ 0 := by simp [h0, hM.ne']
  have hc : ContinuousAt f 0 := by
    unfold f
    unfold ksq at hd ⊢
    fun_prop (disch := assumption)
  have hf : f 0 = leading k A := by simp [f, h0]
  rw [← hf]
  apply (tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto).congr'
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  rw [effective, order, smul_comm _ (t^2), inv_smul_smul₀ (pow_ne_zero _ ht')]

/-- Divide out the two-derivative scale E². Each correction is then
multiplied by (E²/M²)^(n+1), as in DerivativeExpansion.correction. -/
def normalized (g E : ℝ) (k : Vec) (n : ℕ) : Vec →L[ℝ] Vec :=
  (g^2 * (-ksq k / E^2)^(n+1)) • ((E^2)⁻¹ • maxwell k)

variable {M E : ℝ} {k : Vec}

theorem uniform (h : Band M E k) (he : 0 < E) (g : ℝ) (n : ℕ) :
    ‖normalized g E k n‖ ≤ 5 * g^2 := by
  have hv : |-ksq k / E^2| ≤ 1 := by
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg E)]
    exact (div_le_one (sq_pos_of_pos he)).mpr h.virtuality
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro A
  rw [normalized, smul_apply, smul_apply,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (sq_nonneg g), abs_pow, abs_of_pos (by positivity : 0 < (E^2)⁻¹)]
  have hl : (E^2)⁻¹ * ‖maxwell k A‖ ≤ 5 * ‖A‖ := by
    rw [inv_mul_le_iff₀ (sq_pos_of_pos he)]
    exact (h.maxwell_bound A).trans_eq (by ring)
  calc
    _ ≤ g^2 * 1 * (5 * ‖A‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hv) (sq_nonneg _))
        hl (by positivity) (by positivity)
    _ = _ := by ring

theorem matching (he : 0 < E) (g M : ℝ) (k A : Vec) (n : ℕ) :
    correction (normalized g E k) (E^2 / M^2) A n = (E^2)⁻¹ • term M g k A n := by
  rw [correction, normalized, smul_apply,
    smul_apply, term_eq, ← show leading k A = maxwell k A from rfl]
  simp only [smul_smul]
  congr 1
  have hc : E^2 / M^2 * (-ksq k / E^2) = ratio M k := by
    rw [ratio, div_mul_div_comm, mul_comm (E^2), mul_div_mul_right _ _ (sq_pos_of_pos he).ne']
  rw [← hc, mul_pow]
  ring

theorem expansion (h : Band M E k) (he : 0 < E) (g : ℝ) (A : Vec) :
    HasSum (correction (normalized g E k) (E^2 / M^2) A)
      ((E^2)⁻¹ • (effective M g k A - leading k A)) ∧
    ‖(E^2)⁻¹ • (effective M g k A - leading k A)‖ ≤
      5 * g^2 * ‖A‖ * (E^2 / M^2) / (1 - E^2 / M^2) := by
  have hs := (series h.pole g A).const_smul ((E^2)⁻¹)
  simp_rw [← matching he] at hs
  refine ⟨hs, ?_⟩
  have hb := (error_bound _ A (uniform h he g) (by positivity) h.small).2
  rwa [hs.tsum_eq] at hb

end
end FromAxioms.PhotonOperators
