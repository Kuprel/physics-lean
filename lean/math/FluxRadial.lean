import math.FluxConditioning
import math.FluxConcentration

/-!
# A radial average conditional on the nesting disk

The fixed-height damping lies in the unit interval. Cutting off an
orbital changes its expectation by at most the omitted probability,
even with the truncated weight normalized to one.
-/
namespace Theory.Droplet.Flux.Position
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Husimi Filter Topology

def partialMass (N j r : ℕ) (y : ℝ) :=
  ∫ z in domain N, shade r y z * weightAt j z

def radial (N j r : ℕ) (y : ℝ) := partialMass N j r y / mass N j

variable {N : ℕ} {y b : ℝ} {J : ℕ → ℕ}

theorem partial_bounds (N j r : ℕ) (hy : 0 < y) :
    0 ≤ partialMass N j r y ∧ partialMass N j r y ≤ mass N j := by
  refine ⟨integral_nonneg fun z => mul_nonneg (shade_bounds r hy z).1
    (weightAt_nonneg _ _),?_⟩
  exact integral_mono (weighted_integrable _ _ hy).integrableOn (weightAt_integrable _).integrableOn
    fun z => mul_le_of_le_one_left (weightAt_nonneg _ _) (shade_bounds r hy z).2

theorem partial_complement (N j r : ℕ) (hy : 0 < y) :
    0 ≤ average j r y * massAt j - partialMass N j r y ∧
      average j r y * massAt j - partialMass N j r y ≤ massAt j - mass N j := by
  rw [Husimi.average,div_mul_cancel₀ _ (massAt_pos _).ne',partialMass,
    ← integral_add_compl (show MeasurableSet (domain N) from measurableSet_ball)
      (weighted_integrable j r hy),add_sub_cancel_left,outside]
  refine ⟨integral_nonneg fun z => mul_nonneg (shade_bounds r hy z).1
    (weightAt_nonneg _ _),?_⟩
  exact integral_mono (weighted_integrable _ _ hy).integrableOn (weightAt_integrable _).integrableOn
    fun z => mul_le_of_le_one_left (weightAt_nonneg _ _) (shade_bounds r hy z).2

theorem radial_bounds (hn : 0 < N) (j r : ℕ) (hy : 0 < y) :
    0 ≤ radial N j r y ∧ radial N j r y ≤ 1 :=
  ⟨div_nonneg (partial_bounds _ _ _ hy).1 (mass_pos hn _).le,
    (div_le_one (mass_pos hn _)).mpr (partial_bounds _ _ _ hy).2⟩

theorem truncation (hn : 0 < N) (j r : ℕ) (hy : 0 < y) :
    |radial N j r y - average j r y| ≤ 1 - share N j := by
  obtain ⟨u,v⟩ := radial_bounds hn j r hy
  obtain ⟨c,d⟩ := partial_complement N j r hy
  have t : radial N j r y * mass N j = partialMass N j r y :=
    div_mul_cancel₀ _ (mass_pos hn _).ne'
  have a := mul_nonneg u (sub_nonneg.mpr (mass_bound N j))
  have e := mul_le_of_le_one_left (sub_nonneg.mpr (mass_bound N j)) v
  apply (mul_le_mul_iff_left₀ (massAt_pos j)).mp
  rw [share,sub_mul,div_mul_cancel₀ _ (massAt_pos j).ne',one_mul]
  rw [← show ∀ x : ℝ, |x*massAt j| = |x| * massAt j from
    fun x => by rw [abs_mul,abs_of_pos (massAt_pos j)],abs_le]
  constructor <;> nlinarith only [a,e,c,d,t]

theorem radial_rate (b₀ : 0 ≤ b) (b₁ : b < 1)
    (e : Tendsto (fun N => (J N:ℝ)/N) atTop (𝓝 b)) (r m : ℕ)
    {Y : ℕ → ℝ} (hY : ∀ᶠ N in atTop, 0 < Y N) :
    Tendsto (fun N : ℕ => (N:ℝ)^m * (radial N (J N) r (Y N) - average (J N) r (Y N)))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (share_rate b₀ b₁ e m)
  filter_upwards [eventually_gt_atTop 0,hY] with N hn hy
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^m)]
  exact mul_le_mul_of_nonneg_left (truncation hn _ _ hy) (by positivity)

end
end Theory.Droplet.Flux.Position
