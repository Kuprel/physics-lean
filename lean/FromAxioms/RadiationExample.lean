import FromAxioms.RadiationSheet

/-!
# Radiation at rest on a focusing beam

Use the curvature of a unit round spatial three-sphere with a flat time
direction. The stress is that of a homogeneous radiation fluid. Start
counting at π/4 and continue to the caustic at π/2. The incoming entropy
flux and the entropy of the segment are both strictly positive.
-/

namespace FromAxioms.RadiationFluid.Example
noncomputable section
open Matrix Real Set LightSheets Raychaudhuri Horizon

def spatial (i j : Fin 4) : ℝ := if i = j ∧ i ≠ 0 then 1 else 0

def curvature : Tensor := fun a b c d =>
  spatial a c * spatial b d - spatial a d * spatial b c

theorem symmetries : RiemannSymmetries curvature := by
  have hs (i j : Fin 4) : spatial i j = spatial j i := by
    by_cases h : i = j
    · rw [h]
    · simp [spatial, h, Ne.symm h]
  constructor
  · intro a b c d
    unfold curvature
    ring
  · intro a b c d
    unfold curvature
    rw [hs a c, hs b d, hs a d, hs b c]
    ring

theorem tidal_eq : tidal curvature = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tidal, curvature, spatial, ray, quad_vec]

def optics : Optics where
  J t := Real.cos t • (1 : Screen)
  V t := -Real.sin t • (1 : Screen)
  R _ := curvature

theorem propagation : Propagation optics (π / 2) := by
  refine ⟨by positivity, fun _ _ => symmetries, ?_, ?_, ?_, ?_⟩
  · intro t _
    simp only [optics, tidal_eq]
    exact example_bundle t
  · intro t ht
    have h := Real.cos_pos_of_mem_Ioo (x := t)
      ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    simp [optics]
    positivity
  · simp [optics, deformation, Matrix.IsSymm]
  · simp [optics, expansion, deformation]

/-- Temperature T and radiation coefficient chosen for unit spatial curvature. -/
def fluid (G T : ℝ) : Profile where
  a := 1 / (16 * π * G * T ^ 4)
  temp _ := T
  u _ := rest

variable {G ℏ T : ℝ}

theorem omega_eq (G T : ℝ) : (fluid G T).omega = fun _ => 1 := by
  funext t
  simp [fluid, Profile.omega, frequency, rest, ray, dotProduct, Fin.sum_univ_four]

theorem slow (hG : 0 < G) (hT : 0 < T) : (fluid G T).Slow ℏ (π / 2) := by
  refine ⟨by unfold fluid; dsimp; positivity, fun _ _ => hT, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    simp [fluid, rest, quad_vec, eta]
  · intro t _
    simp [fluid, rest]
  · exact fun _ _ => differentiableAt_const _
  · exact fun _ _ => differentiableAt_const _
  · intro t _
    rw [omega_eq]
    simp [fluid, sq_nonneg]
  · intro t _
    rw [omega_eq]
    simp [fluid, hT.le]


theorem source (hG : 0 < G) (hT : 0 < T) : Sourced optics (fluid G T) G (π / 2) := by
  have hp : pressure (fluid G T).a T = 1 / (16 * π * G) := by
    change (1 / (16 * π * G * T ^ 4)) * T ^ 4 = _
    field_simp
  intro t _
  refine ⟨3 / 2, ?_⟩
  change contraction curvature - (8 * π * G) • stress (fluid G T).a T rest = _
  rw [stress_at_rest, density, hp]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [contraction, curvature, spatial, Forces.fluidStress, eta] <;>
    field_simp <;> ring

theorem cut (hG : 0 < G) (hh : 0 < ℏ) (ht : ℏ ≤ T) :
    Cut (fluid G T) ℏ (π / 2) (π / 4) := by
  have hT := hh.trans_le ht
  refine ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, ?_, ?_⟩
  · intro t _
    have he := (slow (ℏ := ℏ) hG hT).energy_pos
      (show π / 4 ∈ Icc (0 : ℝ) (π / 2) from ⟨by positivity, by linarith [Real.pi_pos]⟩)
    rw [show (fluid G T).energy t = (fluid G T).energy (π / 4) from rfl]
    linarith
  · rw [omega_eq, mul_one]
    have hp : 1 ≤ π * (π / 4) := by nlinarith [Real.pi_gt_three]
    exact ht.trans (le_mul_of_one_le_left hT.le hp)


def segment (G T : ℝ) : Beam := (optics.beam (fluid G T)).fromCut (π / 4)

theorem initial_expansion (G T : ℝ) :
    expansion (segment G T).J (segment G T).V 0 = -2 := by
  have hv : optics.V (π / 4) = -optics.J (π / 4) := by
    simp only [optics, Real.sin_pi_div_four, Real.cos_pi_div_four, neg_smul]
  have hj := propagation.regular (π / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩
  simp only [segment, Beam.fromCut, Optics.beam, expansion, deformation, add_zero, hv]
  rw [Matrix.neg_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hj.ne')]
  simp

theorem incoming (hG : 0 < G) (hh : 0 < ℏ) (ht : ℏ ≤ T) :
    (segment G T).s 0 = 1 / (4 * π * G * T) ∧ 0 < (segment G T).s 0 ∧
    (segment G T).s 0 ≤ -expansion (segment G T).J (segment G T).V 0 / (4 * (G * ℏ)) := by
  have hT := hh.trans_le ht
  have hc := cut hG hh ht
  refine ⟨?_, ?_, (hc.conditions propagation (source hG hT) (slow hG hT) hG hh).initial⟩
  · change (fluid G T).flux (π / 4 + 0) = _
    rw [Profile.flux_eq, omega_eq]
    change 4 * (1 / (16 * π * G * T ^ 4)) * T ^ 3 * 1 = _
    field_simp
    ring
  · simpa only [segment, Optics.beam, Beam.fromCut, add_zero] using
      (hc.initial propagation (source hG hT) (slow hG hT) hG hh).1

theorem positive_segment (hG : 0 < G) (hh : 0 < ℏ) (ht : ℏ ≤ T) :
    (segment G T).Conditions G ℏ (π / 4) ∧ (segment G T).area 0 = 1 / 2 ∧
    (segment G T).area (π / 4) = 0 ∧ 0 < (segment G T).entropy (π / 4) ∧
    (segment G T).entropy (π / 4) ≤ 1 / (8 * G * ℏ) := by
  have hT := hh.trans_le ht
  have he := (cut hG hh ht).conditions propagation (source hG hT) (slow hG hT) hG hh
  have hb := (cut hG hh ht).entropy_bounds propagation (source hG hT) (slow hG hT) hG hh
  rw [show π / 2 - π / 4 = π / 4 by ring] at he hb
  have h₀ : (segment G T).area 0 = 1 / 2 := by
    simp [segment, Optics.beam, Beam.area, Beam.fromCut, optics, Real.cos_pi_div_four, div_pow]
    norm_num
  have hz : (segment G T).area (π / 4) = 0 := by
    simp [segment, Optics.beam, Beam.area, Beam.fromCut, optics,
      show π / 4 + π / 4 = π / 2 by ring]
  refine ⟨he, h₀, hz, hb.1, (he.bound hG hh).trans_eq ?_⟩
  change ((segment G T).area 0 - (segment G T).area (π / 4)) / _ = _
  rw [h₀, hz]
  ring

/-! ## A varying profile for the local gradient estimate -/

/-- In units ℏ = 1, both the temperature and the measured frequency
grow as 1 + t. This example tests the matter estimate alone. -/
def warming : Profile where
  a := 1
  temp t := 1 + t
  u t := let r := 1 + t
         ![-(r + r⁻¹) / 2, (r⁻¹ - r) / 2, 0, 0]

theorem warming_frequency : warming.omega = fun t => 1 + t := by
  funext t
  simp [warming, Profile.omega, frequency, dotProduct, ray, Fin.sum_univ_four]
  ring

theorem warming_slow : warming.Slow 1 1 := by
  have hgrad (t : ℝ) (ht : t ∈ Ioo 0 1) : 1 ≤ (1 + t) ^ 3 :=
    one_le_pow₀ (le_add_of_nonneg_right ht.1.le)
  have hd (t : ℝ) : deriv (fun r : ℝ => 1 + r) t = 1 :=
    ((hasDerivAt_id' t).const_add 1).deriv
  refine ⟨one_pos, fun t ht => add_pos_of_pos_of_nonneg one_pos ht.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have h : 0 < 1 + t := by linarith [ht.1]
    simp [warming, quad_vec, eta]
    field_simp
    ring
  · intro t ht
    have h : 0 < 1 + t := by linarith [ht.1]
    change -(1 + t + (1 + t)⁻¹) / 2 < (0 : ℝ)
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by norm_num)
  · intro t _
    exact ((hasDerivAt_id' t).const_add 1).differentiableAt
  · intro t ht
    have h : 1 + t ≠ 0 := by linarith [ht.1]
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> simp [warming] <;> fun_prop (disch := assumption)
  · intro t ht
    rw [warming_frequency]
    simpa [warming, hd, pow_succ] using hgrad t ht
  · intro t ht
    rw [warming_frequency, hd]
    simpa [warming, pow_succ, mul_comm] using hgrad t ht

theorem rising_flux {t : ℝ} (ht : t ∈ Ioo 0 1) :
    0 < deriv warming.flux t ∧ deriv warming.flux t ≤ 2 * π * warming.energy t := by
  rw [(warming_slow.hasDerivAt (Ioo_subset_Icc_self ht)).deriv]
  refine ⟨?_, by simpa using warming_slow.gradient one_pos ht⟩
  have h : 0 < 1 + t := by linarith [ht.1]
  have hd := ((hasDerivAt_id' t).const_add 1).deriv
  rw [Profile.rate, warming_frequency]
  simp [warming, entropyDensity, hd]
  positivity

end
end FromAxioms.RadiationFluid.Example
