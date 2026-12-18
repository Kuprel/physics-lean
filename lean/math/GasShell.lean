import math.GasCaps

/-!
# Normalized Liouville measure of the annulus and its axial projection
-/
namespace Theory.TestGas
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
noncomputable section

def cosine (p : Momentum) := (velocity p).1

@[fun_prop] theorem measurable_cosine : Measurable cosine := measurable_velocity.fst

theorem abs_cosine {p : Momentum} (hp : p ∈ shell) : |cosine p| ≤ 1 := by
  have h := energy_pos hp
  change |p.1 / energy p| ≤ 1
  rw [abs_div, abs_of_pos h, div_le_one h, ← sq_le_sq₀ (abs_nonneg _) h.le, sq_abs, energy_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Every graph prescribing the radius as a function of the first coordinate
has zero three-dimensional volume. -/
theorem radial_graph {g : ℝ → ℝ} (hg : Measurable g) :
    volume {p : Momentum | energy p = g p.1} = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_apply
    (show MeasurableSet {p | energy p = g p.1} from
      measurableSet_eq_fun energy_continuous.measurable (hg.comp measurable_fst))]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  refine Eventually.of_forall fun x => measure_mono_null ?_
    (Measure.addHaar_sphere volume (0:ℂ) (√((g x)^2-x^2)))
  intro z hz
  change energy (x,z) = g x at hz
  rw [Metric.mem_sphere, dist_zero_right, ← hz, energy_sq]
  dsimp
  rw [add_sub_cancel_left, sqrt_sq (norm_nonneg _)]

theorem cosine_fiber (u : ℝ) : volume (shell ∩ {p | cosine p = u}) = 0 := by
  by_cases hu : u = 0
  · subst u
    apply measure_mono_null (t := ({0} : Set ℝ) ×ˢ (univ : Set ℂ))
    · rintro p ⟨hp, he⟩
      change p.1 / energy p = 0 at he
      exact ⟨(div_eq_zero_iff.mp he).resolve_right (energy_pos hp).ne', trivial⟩
    rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  apply measure_mono_null _ (radial_graph (g := fun x => x / u) (by fun_prop))
  rintro p ⟨hp, he⟩
  change p.1 / energy p = u at he
  change energy p = p.1 / u
  rw [eq_div_iff hu, mul_comm, ← (div_eq_iff (energy_pos hp).ne').mp he]

def north (u : ℝ) := shell ∩ cosine ⁻¹' Ici u
def south (u : ℝ) := shell ∩ cosine ⁻¹' Iic (-u)

theorem north_measurable (u : ℝ) : MeasurableSet (north u) :=
  shell_measurable.inter (measurableSet_Ici.preimage measurable_cosine)

theorem south_measurable (u : ℝ) : MeasurableSet (south u) :=
  shell_measurable.inter (measurableSet_Iic.preimage measurable_cosine)

theorem north_volume {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    volume (north u) = ENNReal.ofReal (14*π*(1-u)/3) := by
  have h : cap 1 u ⊆ cap 2 u := fun _ p => ⟨p.1.trans one_le_two, p.2⟩
  have e : north u \ {p | energy p = 1} = cap 2 u \ cap 1 u := by
    ext p
    change ((1 ≤ energy p ∧ energy p ≤ 2) ∧ u ≤ p.1 / energy p) ∧ energy p ≠ 1 ↔
      (energy p ≤ 2 ∧ u * energy p ≤ p.1) ∧ ¬(energy p ≤ 1 ∧ u * energy p ≤ p.1)
    constructor
    · rintro ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
      exact ⟨⟨h2,(le_div_iff₀ (zero_lt_one.trans_le h1)).mp h3⟩,fun h => h4 (h.1.antisymm h1)⟩
    · rintro ⟨⟨h2,h3⟩,h4⟩
      have h1 := lt_of_not_ge (fun H => h4 ⟨H,h3⟩)
      exact ⟨⟨⟨h1.le,h2⟩,(le_div_iff₀ (zero_lt_one.trans h1)).mpr h3⟩, h1.ne'⟩
  rw [← measure_sdiff_null (s := north u) (radial_graph (g := fun _ => 1) measurable_const),
    e, measure_sdiff h (cap_measurable _ _).nullMeasurableSet (by
      rw [cap_volume zero_lt_one hu]; exact ENNReal.ofReal_ne_top),
    cap_volume zero_lt_one hu, cap_volume zero_lt_two hu]
  have nn : 0 ≤ 2 * π * (1:ℝ)^3 * (1-u) / 3 := by
    have := sub_nonneg.mpr hu.2
    positivity
  rw [← ENNReal.ofReal_sub _ nn]
  congr 1
  ring
theorem south_volume {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    volume (south u) = ENNReal.ofReal (14*π*(1-u)/3) := by
  have e : Neg.neg ⁻¹' north u = south u := by
    ext p
    have h : energy (-p) = energy p := by simp [energy]
    change (energy (-p) ∈ Icc 1 2 ∧ u ≤ (-p).1 / energy (-p)) ↔
      (energy p ∈ Icc 1 2 ∧ p.1 / energy p ≤ -u)
    simp only [h, Prod.fst_neg, neg_div, le_neg]
  have hneg : MeasurePreserving Neg.neg (volume : Measure Momentum) volume :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℂ))
  rw [← e, hneg.measure_preimage
    (north_measurable u).nullMeasurableSet, north_volume hu]

theorem shell_volume : volume shell = ENNReal.ofReal (28*π/3) := by
  have e : north 0 ∪ south 0 = shell := by
    ext p
    simp only [north, south, mem_union, mem_inter_iff, mem_preimage, mem_Ici, mem_Iic, neg_zero]
    exact ⟨fun h => h.elim And.left And.left, fun h => (le_total 0 (cosine p)).imp
      (And.intro h) (And.intro h)⟩
  have hd : AEDisjoint volume (north 0) (south 0) := by
    refine measure_mono_null ?_ (cosine_fiber 0)
    rintro p ⟨⟨hp,h₁⟩,_,h₂⟩
    exact ⟨hp, le_antisymm (by simpa using (show cosine p ≤ -(0:ℝ) from h₂)) h₁⟩
  have h : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  rw [← e, measure_union₀ (south_measurable _).nullMeasurableSet hd,
    north_volume h, south_volume h, sub_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

def momentLaw : Measure Momentum := (volume shell)⁻¹ • volume.restrict shell

instance moment_probability : IsProbabilityMeasure momentLaw := by
  constructor
  rw [momentLaw, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    shell_volume, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]

theorem in_shell : ∀ᵐ p ∂momentLaw, p ∈ shell :=
  Measure.ae_smul_measure_le _ (ae_restrict_mem shell_measurable)


end
end Theory.TestGas
