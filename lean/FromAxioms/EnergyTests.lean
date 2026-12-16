import FromAxioms.FiniteGap
import FromAxioms.PhysicalSources

/-!
# Spectral tests for field and action models

The floor in A22 is per generator. Keep the generator fixed as the
number of copies or the amplitude of a classical trial grows. An
additive offset or a sublinear error in the copy energy is harmless.
-/
namespace FromAxioms.EnergyTests
noncomputable section
open Set Filter Topology SourceNode

variable {G : Type*} {s : G → Set ℝ}

/-- A large-copy comparison is sufficient. The observed energies need
not be exactly additive, and the comparison need only hold eventually. -/
theorem rate (a22 : A22 s) (g : G) (a : ℕ → ℝ) {x : ℝ}
    (trial : ∀ᶠ n in atTop, ∃ e ∈ s g, e ≤ a n)
    (lim : Tendsto (fun n => a n / (n:ℝ)) atTop (𝓝 x)) : 0 ≤ x := by
  obtain ⟨L,lower⟩ := a22 g
  have floor := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop L
  refine le_of_tendsto_of_tendsto floor lim ?_
  filter_upwards [trial] with n hn
  obtain ⟨e,he,le⟩ := hn
  exact div_le_div_of_nonneg_right ((lower he).trans le) (Nat.cast_nonneg _)

theorem copies (a22 : A22 s) (g : G) (vac x : ℝ) (error : ℕ → ℝ)
    (sublinear : Tendsto (fun n => error n / (n:ℝ)) atTop (𝓝 0))
    (trial : ∀ᶠ n : ℕ in atTop, ∃ e ∈ s g, e ≤ vac + n * x + error n) : 0 ≤ x := by
  refine rate a22 g _ trial ?_
  have h := (((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop vac).add
    (tendsto_const_nhds (x := x))).add sublinear
  rw [zero_add,add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ne := (Nat.cast_pos.mpr hn : (0:ℝ) < n).ne'
  field_simp

/-- The frame comparison determines the action on any separating
family of readings. The set of transformations being compared must be
identified physically. This does not introduce a gauge group into A19. -/
theorem action {I J W Y : Type*} (change : I → W → W) (value : W → Y)
    (test : Y → J → ℝ) (separates : Function.Injective test) (base : I)
    (id : ∀ w, change base w = w)
    (a19 : A19 (fun i w => test (value (change i w)))) (i : I) (w : W) :
    value (change i w) = value w := by
  apply separates
  funext j
  simpa only [id] using a19 i base w j

/-- Absolute convergence for every pair of unit-interval rescalings
is equivalent to a single test at the unscaled point. -/
theorem expansion {I : Type*} (a : I → ℂ) (d k : I → ℕ) :
    (∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1,
      Summable (fun i => ‖(t ^ d i * u ^ k i) • a i‖)) ↔
      Summable (fun i => ‖a i‖) := by
  constructor
  · intro h
    simpa using h 1 ⟨zero_le_one,le_rfl⟩ 1 ⟨zero_le_one,le_rfl⟩
  · intro h t ht u hu
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ h
    intro i
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg hu.1 _))]
    exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀
      (pow_le_one₀ ht.1 ht.2) (pow_nonneg hu.1 _) (pow_le_one₀ hu.1 hu.2))

/-- An arbitrary bounded-below spectrum can be compared with a
quadratic energy plus a constant at every trial amplitude. Any negative
direction would violate the same lower bound at large amplitude. -/
theorem stable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a22 : A22 s) (g : G) (vac : ℝ) (B : E →ₗ[ℝ] E) (symm : B.IsSymmetric)
    (trial : ∀ x, ∃ e ∈ s g, e ≤ vac + inner ℝ (B x) x) : FiniteGap.Stable B := by
  refine ⟨symm,?_⟩
  intro x
  apply copies a22 g vac _ (fun _ => 0) (by simp)
  filter_upwards with n
  obtain ⟨e,he,le⟩ := trial (Real.sqrt n • x)
  refine ⟨e,he,?_⟩
  rw [map_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc,
    Real.mul_self_sqrt (Nat.cast_nonneg _)] at le
  simpa using le

end
end FromAxioms.EnergyTests
