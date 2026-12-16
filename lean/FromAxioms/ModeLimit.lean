import FromAxioms.ModeLattice

/-!
# A thermodynamic limit with an integrable infrared singularity

The zero mode is counted separately. Off the zero cell, the sampled
radius is at least the point radius divided by 1 + √d, uniformly as
the mesh shrinks. This allows a radially decreasing integrable bound.
-/
namespace FromAxioms.ModeLattice
open MeasureTheory Real Set Filter Topology
noncomputable section
variable {d : ℕ} {a : ℝ}

theorem close (ha : 0 < a) (x : Space d) :
    ‖mode a (index a x) - x‖ ≤ √(d:ℝ) * a := by
  have h (i : Fin d) : ‖(mode a (index a x) - x) i‖ ≤ a := by
    change ‖(⌊x i / a⌋ : ℝ)*a - x i‖ ≤ a
    rw [norm_eq_abs,abs_le]
    constructor <;> linarith [(le_div_iff₀ ha).mp (Int.floor_le (x i / a)),
      (div_lt_iff₀ ha).mp (Int.lt_floor_add_one (x i / a))]
  rw [PiLp.norm_eq_of_L2]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2))).trans ?_
  simp [Real.sqrt_mul, Real.sqrt_sq ha.le]

theorem first (ha : 0 < a) (z : Modes d) (hz : mode a z ≠ 0) :
    a ≤ ‖mode a z‖ := by
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    apply hz
    ext i
    simp [mode,h]
  refine le_trans ?_ (PiLp.norm_apply_le (mode a z) i)
  have hi' : (1:ℝ) ≤ |(z i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  change a ≤ ‖(z i : ℝ) * a‖
  rw [norm_eq_abs, abs_mul,abs_of_pos ha]
  exact le_mul_of_one_le_left ha.le hi'

theorem radius (ha : 0 < a) (x : Space d) (hz : mode a (index a x) ≠ 0) :
    (1 + √(d:ℝ))⁻¹ * ‖x‖ ≤ ‖mode a (index a x)‖ := by
  rw [inv_mul_le_iff₀ (by positivity)]
  have h := (close ha x).trans (mul_le_mul_of_nonneg_left
    (first ha _ hz) (Real.sqrt_nonneg _))
  linarith [norm_sub_norm_le (mode a (index a x)) x, norm_sub_norm_le x (mode a (index a x)),
    norm_sub_rev (mode a (index a x)) x]

variable {mesh : ℕ → ℝ}

theorem sample (ha : ∀ n, 0 < mesh n) (ht : Tendsto mesh atTop (𝓝 0)) (x : Space d) :
    Tendsto (fun n => mode (mesh n) (index (mesh n) x)) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => close (ha n) x)
    (by simpa using ht.const_mul (√(d:ℝ)))

variable [NeZero d]

theorem off_origin : ∀ᵐ x : Space d, x ≠ 0 := by
  rw [ae_iff]
  simp

def density (a : ℝ) (F : Space d → ℝ) := ∑' z : Modes d, a^d * F (mode a z)

theorem limit (ha : ∀ n, 0 < mesh n) (ht : Tendsto mesh atTop (𝓝 0))
    {F : ℕ → Space d → ℝ} {f : Space d → ℝ} (W : ℝ → ℝ)
    (hi : Integrable (fun x : Space d => W ‖x‖))
    (hw : AntitoneOn W (Ioi 0)) (hn : ∀ r, 0 < r → 0 ≤ W r)
    (hz : ∀ n, F n 0 = 0) (hb : ∀ n y, y ≠ 0 → ‖F n y‖ ≤ W ‖y‖)
    (hc : ∀ (x : Space d), x ≠ 0 → ∀ y : ℕ → Space d, Tendsto y atTop (𝓝 x) →
        Tendsto (fun n => F n (y n)) atTop (𝓝 (f x))) :
    Tendsto (fun n => density (mesh n) (F n)) atTop (𝓝 (∫ x, f x)) := by
  let c := (1+√(d:ℝ))⁻¹
  have hp : 0 < c := by unfold c; positivity
  have hi' := (integrable_comp_smul_iff volume (fun x : Space d => W ‖x‖) hp.ne').mpr hi
  have bound (n : ℕ) : ∀ᵐ x : Space d, ‖step (mesh n) (F n) x‖ ≤ W ‖c • x‖ := by
    filter_upwards [off_origin] with x hx
    rw [step,norm_smul,Real.norm_of_nonneg hp.le]
    have hx' := mul_pos hp (norm_pos_iff.mpr hx)
    by_cases h : mode (mesh n) (index (mesh n) x) = 0
    · rw [h,hz,norm_zero]
      exact hn _ hx'
    exact (hb _ _ h).trans (hw hx' (norm_pos_iff.mpr h) (radius (ha _) x h))
  have e (n : ℕ) : density (mesh n) (F n) = ∫ x, step (mesh n) (F n) x :=
    (sum_eq (ha n) _ (hi'.mono' (step_meas _ _).aestronglyMeasurable (bound n))).tsum_eq
  simp_rw [e]
  refine tendsto_integral_of_dominated_convergence _ (fun _ => (step_meas _ _).aestronglyMeasurable)
    hi' bound ?_
  filter_upwards [off_origin] with x hx
  exact hc x hx _ (sample ha ht x)
end
end FromAxioms.ModeLattice
