import FromAxioms.NullAlgebraGraphs

/-!
# Recovering the entropy of vectors dominated by the vacuum

Suppose the unit state vector has the form ψ = BΩ for a bounded
operator B in the complementary algebra. Then (√r ψ,B*ψ) belongs to
the scaled graph at parameter r. Testing the projection against this
vector bounds the integrand by C/(1+r)² whenever ‖B‖² ≤ C and C ≥ 1.
This yields entropy convergence for uniformly bounded preparations.
-/
namespace FromAxioms.RelativeGraph
noncomputable section
open DoubleCommutant Submodule Set Filter Topology CutEntropy MeasureTheory Real
open scoped InnerProductSpace ClosedSubmodule

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem test_floor {K : Submodule ℝ E} [K.HasOrthogonalProjection] {v z : E} {r C : ℝ}
    (hr : 0 < r) (hc : 1 ≤ C) (hz : z ∈ K) (vz : ⟪v,z⟫_ℝ = √r)
    (zz : ‖z‖^2 ≤ r+C) :
    1/(1+r) - ‖K.starProjection v‖^2/r ≤ C / (1+r)^2 := by
  have e : ⟪K.starProjection v,z⟫_ℝ = √r := by
    rw [K.inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr hz,vz]
  have u : r ≤ ‖K.starProjection v‖^2 * (r+C) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜:=ℝ)
      (K.starProjection v) z) 2
    rw [e,Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt hr.le,mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left zz (sq_nonneg _))
  have cp : 0 < r+C := by linarith
  have lb : 1/(r+C) ≤ ‖K.starProjection v‖^2/r :=
    (div_le_div_iff₀ cp hr).mpr (by simpa only [one_mul] using u)
  have bp : 0 < 1+r := by linarith
  refine (sub_le_sub le_rfl lb).trans ?_
  rw [div_sub_div _ _ bp.ne' cp.ne']
  apply (div_le_div_iff₀ (mul_pos bp cp) (by positivity)).mpr
  have ee := mul_le_mul_of_nonneg_left (show 1+r ≤ r+C by linarith) (show 0 ≤ C*(1+r) by
    have : 0 < C := by linarith
    positivity)
  nlinarith only [ee,sq_nonneg (1+r)]
end

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace X] {M : ℝ → Algebra H} (inc : Monotone M) (a : H) (ha : ‖a‖ = 1)
    (cyc : ∀ t, Cyclic (M t) a) {ψ : X → H} (p : Continuous ψ) (u : ∀ x, ‖ψ x‖ = 1)

theorem deficit_le {x : X} {t C : ℝ} (hc : 1 ≤ C)
    (B : M t) (hb : ψ x = B.val a) (hn : ‖B.val‖^2 ≤ C) (r : Param) :
    (system M inc a ha cyc p u).deficit x t r ≤ C/(1+(r:ℝ))^2 := by
  let z := direct (M t) (√(r:ℝ) • a) B (ψ x)
  refine test_floor (K:=generated (direct (M t) (√(r:ℝ) • a)) (ψ x))
    (v:=vec (ψ x) 0) (z:=z) r.property hc (generator B) ?_ ?_
  · unfold z direct
    rw [B.val.map_smul_of_tower,← hb]
    simp [vec,real_inner_smul_right,u]
  change ‖z‖^2 ≤ _
  have n := (star B.val).le_opNorm (ψ x)
  rw [norm_star,u,mul_one] at n
  have h := (pow_le_pow_left₀ (norm_nonneg _) n 2).trans hn
  unfold z direct
  rw [B.val.map_smul_of_tower,← hb]
  simpa only [vec,WithLp.prod_norm_sq_eq_of_L2,WithLp.fst,WithLp.snd,
    WithLp.ofLp_toLp,norm_smul,u,mul_one,Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt r.property.le]
    using! add_le_add_right h (r:ℝ)
end
end FromAxioms.RelativeGraph
