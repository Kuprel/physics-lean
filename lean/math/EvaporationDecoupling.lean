import math.EvaporationRecords

/-!
# A common pure state of the inaccessible system

This file works with the regulated joint amplitudes in EvaporationRecords.
The hidden state can contain any number of excitations and can change with
the regulator. The same state must work for every input at that regulator.

For each fixed input, the joint state approaches a product with that
hidden state whenever the radiation converges to an isometric channel.
Conversely, concentration on a common hidden ray implies coherence of
the limiting radiation kernel. No uniform energy gap is used.
-/

namespace Theory.EvaporationRecords
open Filter EvaporationEndpoint
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {H K J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

abbrev Hidden (J : Type) := EuclideanSpace ℂ (Option J)

namespace Emission
variable [Fintype J] (S : Emission H K J)

/-- Include the empty state as an ordinary coordinate. -/
def op : Option J → H →ₗ[ℂ] K
  | none => S.empty
  | some j => S.branch j

theorem sum_norm (ψ : H) : ∑ i, ‖S.op i ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [Fintype.sum_option]
  exact S.balance ψ

/-- The hidden vector obtained by testing the radiation against x. -/
def slice (ψ : H) (x : K) : Hidden J :=
  WithLp.toLp 2 fun i => ⟪x, S.op i ψ⟫_ℂ

theorem slice_apply (ψ : H) (x : K) (i : Option J) :
    S.slice ψ x i = ⟪x, S.op i ψ⟫_ℂ := rfl

theorem gram (ψ χ : H) (x y : K) :
    ⟪S.slice χ y, S.slice ψ x⟫_ℂ = S.radiation ψ χ x y := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, slice_apply, inner_conj_symm]
  rw [Fintype.sum_option]
  rfl

/-- The radiation amplitude conditional on the hidden vector u. -/
def projected (u : Hidden J) : H →ₗ[ℂ] K :=
  ∑ i, conj (u i) • S.op i

theorem project_slice (u : Hidden J) (ψ : H) (x : K) :
    ⟪u, S.slice ψ x⟫_ℂ = ⟪x, S.projected u ψ⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, slice_apply, projected,
    LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right, mul_comm]

/-- Squared norm of the difference of two joint vectors. -/
def mismatch (u : Hidden J) (ψ : H) (v : K) : ℝ :=
  ∑ i, ‖S.op i ψ - u i • v‖ ^ 2

theorem mismatch_nonneg (u : Hidden J) (ψ : H) (v : K) :
    0 ≤ S.mismatch u ψ v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mismatch_eq (u : Hidden J) (ψ : H) (v : K) :
    S.mismatch u ψ v =
      ‖ψ‖ ^ 2 - 2 * (⟪u, S.slice ψ v⟫_ℂ).re + ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have term (i : Option J) :
      ‖S.op i ψ - u i • v‖ ^ 2 =
        ‖S.op i ψ‖ ^ 2 - 2 * (S.slice ψ v i * conj (u i)).re + ‖u i‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), inner_re_symm, inner_smul_left, norm_smul, mul_pow,
      slice_apply, mul_comm (conj (u i))]
    rfl
  simp_rw [mismatch, term]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, S.sum_norm, ← Finset.mul_sum,
    ← Complex.re_sum, ← Finset.sum_mul, EuclideanSpace.norm_sq_eq u, PiLp.inner_apply]
  simp only [RCLike.inner_apply]

theorem pythagoras {u : Hidden J} (hu : ‖u‖ = 1) (ψ : H) (v : K) :
    S.mismatch u ψ v = ‖ψ‖ ^ 2 - ‖S.projected u ψ‖ ^ 2 + ‖v - S.projected u ψ‖ ^ 2 := by
  rw [S.mismatch_eq, S.project_slice, hu, norm_sub_sq (𝕜 := ℂ)]
  change _ = _ + (‖v‖ ^ 2 - 2 * (⟪v, S.projected u ψ⟫_ℂ).re + ‖S.projected u ψ‖ ^ 2)
  ring

theorem projection_error {u : Hidden J} (hu : ‖u‖ = 1) (ψ : H) :
    S.mismatch u ψ (S.projected u ψ) = ‖ψ‖ ^ 2 - ‖S.projected u ψ‖ ^ 2 := by
  simp [S.pythagoras hu]

private theorem slice_estimate (x : K) (f : Option J → K) (z : Hidden J)
    (he : ∀ i, z i = ⟪x, f i⟫_ℂ) :
    ‖z‖ ^ 2 ≤ ‖x‖ ^ 2 * ∑ i, ‖f i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [he, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_inner_le_norm _ _)

theorem slice_bound (ψ : H) (x : K) : ‖S.slice ψ x‖ ≤ ‖x‖ * ‖ψ‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, ← S.sum_norm ψ]
  exact slice_estimate x (fun i => S.op i ψ) _ (S.slice_apply ψ x)

theorem slice_distance (u : Hidden J) (ψ : H) (x v : K) :
    ‖S.slice ψ x - ⟪x, v⟫_ℂ • u‖ ≤ ‖x‖ * Real.sqrt (S.mismatch u ψ v) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (S.mismatch_nonneg _ _ _)]
  refine slice_estimate x (fun i => S.op i ψ - u i • v) _ (fun i => ?_)
  simp only [PiLp.sub_apply, PiLp.smul_apply, slice_apply, inner_sub_right,
    inner_smul_right, smul_eq_mul, mul_comm]

theorem radiation_bound (ψ χ : H) (x y : K) :
    ‖S.radiation ψ χ x y‖ ≤ ‖ψ‖ * (‖χ‖ * ‖y‖) * ‖x‖ := by
  rw [← S.gram]
  refine ((norm_inner_le_norm _ _).trans (mul_le_mul (S.slice_bound χ y)
    (S.slice_bound ψ x) (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

theorem radiation_channel : Channel S.radiation := by
  constructor
  · intro χ y
    exact ⟨S.projected (S.slice χ y), fun ψ x => by rw [← S.gram, S.project_slice]⟩
  · intro ψ χ x y
    rw [← S.gram, ← S.gram, inner_conj_symm]
  · intro ψ x
    rw [← S.gram]
    exact inner_self_nonneg (𝕜 := ℂ)

/-- The projection test directly bounds the error in each matrix element,
independently of the hidden dimension. -/
theorem projected_bound {u : Hidden J} (hu : ‖u‖ = 1) (ψ χ : H) (x y : K) :
    ‖S.radiation ψ χ x y - ⟪x, S.projected u ψ⟫_ℂ * ⟪S.projected u χ, y⟫_ℂ‖ ≤
      ‖y‖ * ‖χ‖ * (‖x‖ * Real.sqrt (‖ψ‖ ^ 2 - ‖S.projected u ψ‖ ^ 2)) := by
  have h := S.slice_distance u ψ x (S.projected u ψ)
  rw [S.projection_error hu] at h
  have e : ⟪S.slice χ y, u⟫_ℂ = ⟪S.projected u χ, y⟫_ℂ := by
    rw [← inner_conj_symm, S.project_slice, inner_conj_symm]
  rw [← S.gram, ← e, ← inner_smul_right, ← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul (S.slice_bound χ y) h (norm_nonneg _) (by positivity))

end Emission

variable {α : Type} {ι : α → Type} [∀ n, Fintype (ι n)] {L : Filter α}
    {S : ∀ n, Emission H K (ι n)} {Φ : H → H → K → K → ℂ}

/-- For every fixed unit input the probability outside the same hidden
ray tends to zero. The order of the quantifiers matters. -/
def CommonRay (L : Filter α) (S : ∀ n, Emission H K (ι n)) : Prop :=
  ∃ u : ∀ n, Hidden (ι n), (∀ n, ‖u n‖ = 1) ∧
    ∀ ψ, Tendsto (fun n => ‖ψ‖ ^ 2 - ‖(S n).projected (u n) ψ‖ ^ 2) L (𝓝 0)

/-- A common hidden ray forces the two-by-two minors of the limiting radiation kernel (`Minors`) to vanish. The
projected amplitudes need no phase convention compatible across regulators. Products of amplitudes suffice. -/
theorem minors_of_common [L.NeBot]
    (hf : MatrixLimit L (fun n => (S n).radiation) Φ)
    (hc : CommonRay L S) : Minors Φ := by
  obtain ⟨u, hu, hp⟩ := hc
  let B (n : α) := (S n).projected (u n)
  have hh (ψ χ : H) (x y : K) :
      Tendsto (fun n => ⟪x, B n ψ⟫_ℂ * ⟪B n χ, y⟫_ℂ) L (𝓝 (Φ ψ χ x y)) := by
    have hd : Tendsto (fun n => (S n).radiation ψ χ x y -
        ⟪x, B n ψ⟫_ℂ * ⟪B n χ, y⟫_ℂ) L (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have hz := ((hp ψ).sqrt.const_mul ‖x‖).const_mul (‖y‖ * ‖χ‖)
      rw [Real.sqrt_zero, mul_zero, mul_zero] at hz
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
        (fun _ => norm_nonneg _) (fun n => (S n).projected_bound (hu n) ψ χ x y)
    simpa only [sub_zero, sub_sub_cancel] using (hf ψ χ x y).sub hd
  intro ψ χ x y a z
  apply tendsto_nhds_unique_of_eventuallyEq ((hh ψ χ x y).mul (hh a a z z))
    ((hh ψ a x z).mul (hh a χ z y))
  filter_upwards with n
  ring

open scoped Classical in
/-- Normalize a hidden vector, choosing the empty state when it vanishes. -/
def direction [Fintype J] (z : Hidden J) : Hidden J :=
  if z = 0 then EuclideanSpace.single none 1 else (‖z‖ : ℂ)⁻¹ • z

theorem unit_direction [Fintype J] (z : Hidden J) : ‖direction z‖ = 1 := by
  classical
  by_cases hz : z = 0 <;> simp [direction, hz, norm_smul, PiLp.norm_single]

theorem norm_smul_direction [Fintype J] (z : Hidden J) : (‖z‖ : ℂ) • direction z = z := by
  classical
  by_cases hz : z = 0 <;> simp [direction, hz, smul_smul]

private theorem direction_inner [Fintype J] {z : Hidden J} (hz : z ≠ 0) (w : Hidden J) :
    (⟪direction z, w⟫_ℂ).re = ‖z‖⁻¹ * (⟪z, w⟫_ℂ).re := by
  classical
  rw [direction, ite_eq_right hz, inner_smul_left, map_inv₀, Complex.conj_ofReal,
    ← Complex.ofReal_inv]
  simp [Complex.mul_re]

/-- For a proposed isometry V, a single unit input a fixes the phases.
Only real parts of the indicated interference terms are needed. -/
theorem factor_joint (a : H) (ha : ‖a‖ = 1) (V : H →ₗᵢ[ℂ] K)
    (hc : ∀ ψ, Tendsto (fun n => ((S n).radiation ψ a (V ψ) (V a)).re) L (𝓝 (‖ψ‖ ^ 2))) :
    ∃ u : ∀ n, Hidden (ι n), (∀ n, ‖u n‖ = 1) ∧
      ∀ ψ, Tendsto (fun n => (S n).mismatch (u n) ψ (V ψ)) L (𝓝 0) := by
  let z (n : α) := (S n).slice a (V a)
  have hdiag : Tendsto (fun n => ‖z n‖ ^ 2) L (𝓝 1) := by
    have hh := hc a
    rw [ha, one_pow] at hh
    refine hh.congr' (.of_forall fun n => ?_)
    rw [← (S n).gram]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hn : Tendsto (fun n => ‖z n‖) L (𝓝 1) := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using hdiag.sqrt
  refine ⟨fun n => direction (z n), fun n => unit_direction _, fun ψ => ?_⟩
  have hs : Tendsto (fun n => (⟪direction (z n), (S n).slice ψ (V ψ)⟫_ℂ).re)
      L (𝓝 (‖ψ‖ ^ 2)) := by
    have hh := (hn.inv₀ one_ne_zero).mul (hc ψ)
    rw [inv_one, one_mul] at hh
    apply hh.congr'
    filter_upwards [hn.eventually_const_lt zero_lt_one] with n hpos
    rw [direction_inner (norm_pos_iff.mp hpos)]
    unfold z
    rw [(S n).gram]
  simp_rw [Emission.mismatch_eq, unit_direction, V.norm_map, one_pow, one_mul]
  have t := ((tendsto_const_nhds (x := ‖ψ‖ ^ 2)).sub (hs.const_mul 2)).add_const (‖ψ‖ ^ 2)
  convert! t using 2
  ring

theorem common_of_isometry [Nontrivial H] (V : H →ₗᵢ[ℂ] K)
    (hf : MatrixLimit L (fun n => (S n).radiation) Φ)
    (hV : ∀ ψ χ x y, Φ ψ χ x y = ⟪x, V ψ⟫_ℂ * ⟪V χ, y⟫_ℂ) :
    CommonRay L S := by
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : H)
  let a := (‖a₀‖ : ℂ)⁻¹ • a₀
  have ha : ‖a‖ = 1 := by simp [a, norm_smul, ha₀]
  have hc (ψ : H) :
      Tendsto (fun n => ((S n).radiation ψ a (V ψ) (V a)).re) L (𝓝 (‖ψ‖ ^ 2)) := by
    have h := (Complex.continuous_re.tendsto _).comp (hf ψ a (V ψ) (V a))
    rw [hV, V.inner_map_map, V.inner_map_map, inner_self_eq_norm_sq_to_K a, ha,
      RCLike.ofReal_one, one_pow, mul_one] at h
    have he : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [he] at h
    exact h
  obtain ⟨u, hu, hp⟩ := factor_joint a ha V hc
  refine ⟨u, hu, fun ψ => ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hp ψ)
  · intro n
    dsimp only
    rw [← (S n).projection_error (hu n) ψ]
    exact (S n).mismatch_nonneg _ _ _
  · intro n
    dsimp only
    rw [(S n).pythagoras (hu n) ψ (V ψ)]
    exact le_add_of_nonneg_right (sq_nonneg _)

end
end Theory.EvaporationRecords
