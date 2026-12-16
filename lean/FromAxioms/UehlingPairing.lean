import FromAxioms.UehlingBounds
import FromAxioms.YukawaSource

/-!
# Superposing Yukawa transforms

The integration over the spectrum can be exchanged with testing
in both spaces. Near the origin use the locally integrable bound
1/|x|². In momentum space the bound is independent of momentum.
-/
namespace FromAxioms.Uehling
noncomputable section
open Real Set Filter MeasureTheory Topology
open QEDCoulomb FourierTransform
open scoped SchwartzMap

theorem exchange (φ : 𝓢(Space, ℂ)) (H : ℝ → Space → ℝ) (B : Space → ℝ)
    (hm : Measurable (Function.uncurry H)) (hp : ∀ t > 1, ∀ x, 0 ≤ H t x)
    (hint : ∀ x ≠ 0, IntegrableOn (fun t => H t x) (Ioi 1))
    (hb : ∀ x ≠ 0, (∫ t in Ioi (1:ℝ), H t x) ≤ B x)
    (hi : Integrable (fun x => B x * ‖φ x‖)) :
    (∫ x, (∫ t in Ioi (1:ℝ), H t x) • φ x) = ∫ t in Ioi (1:ℝ), ∫ x, H t x • φ x := by
  have h0 : ∀ᵐ x : Space, x ≠ 0 := by simp [ae_iff]
  have hmeas : Measurable (Function.uncurry (fun t x => H t x • φ x)) :=
    hm.smul (φ.continuous.measurable.comp measurable_snd)
  have hprod : Integrable (Function.uncurry (fun t x => H t x • φ x))
      ((volume.restrict (Ioi (1:ℝ))).prod volume) := by
    refine (integrable_prod_iff' hmeas.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [h0] with x hx
      exact (hint x hx).smul_const (φ x)
    · refine hi.mono' hmeas.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable ?_
      filter_upwards [h0] with x hx
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _))
      rw [← integral_mul_const]
      apply le_of_eq
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      simp only [Function.uncurry_apply_pair,norm_smul,Real.norm_of_nonneg (hp t ht x)]
  rw [integral_integral_swap hprod]
  simp only [integral_smul_const]

def Q (k : Space) := (2*π)^2 * ‖k‖^2

def layer (m t : ℝ) (x : Space) := weight t * YukawaSource.kernel (mass m t) x

theorem layer_integral (m : ℝ) (x : Space) :
    (∫ t in Ioi (1:ℝ), layer m t x) = (4*π*‖x‖)⁻¹ * shape m ‖x‖ := by
  rw [shape,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  unfold layer YukawaSource.kernel YukawaSource.radial tail
  rw [mul_inv]
  ring


variable {m : ℝ}

theorem frequency (hm : 0 < m) (φ : 𝓢(Space, ℂ)) :
    (∫ k, transform m (Q k) • φ k) =
      ∫ t in Ioi (1:ℝ), ∫ k, pole m (Q k) t • φ k := by
  refine exchange φ (fun t k => pole m (Q k) t) (fun _ => (3/2)/(2*m)^2)
    (by unfold Function.uncurry Q pole mass weight; fun_prop) ?_ ?_ ?_
    ((φ.integrable (μ := volume)).norm.const_mul _)
  · intro t ht k
    have hw := (weight_bounds ht).1
    unfold pole Q
    positivity
  · exact fun k _ => (pole_bound hm (Q := Q k) (by unfold Q; positivity)).1
  · exact fun k _ => (pole_bound hm (Q := Q k) (by unfold Q; positivity)).2.2

theorem radial_bound (hm : 0 < m) {r : ℝ} (hr : 0 < r) :
    (4*π*r)⁻¹ * shape m r ≤ 3/(16*π*m) * (r^2)⁻¹ * exp (-(2*m*r)) := by
  refine (mul_le_mul_of_nonneg_left (tail_bound hm hr).2.2 (by positivity)).trans_eq ?_
  field_simp
  ring

theorem position (hm : 0 < m) (φ : 𝓢(Space, ℂ)) :
    (∫ x, ((4*π*‖x‖)⁻¹ * shape m ‖x‖) • φ x) =
      ∫ t in Ioi (1:ℝ), ∫ x, layer m t x • φ x := by
  simp_rw [← layer_integral]
  refine exchange φ (layer m) (fun x => 3/(16*π*m) * (‖x‖^2)⁻¹)
    (by unfold Function.uncurry layer YukawaSource.kernel YukawaSource.radial weight mass; fun_prop)
    ?_ ?_ ?_ ?_
  · intro t ht x
    have hw := (weight_bounds ht).1
    unfold layer YukawaSource.kernel YukawaSource.radial
    positivity
  · intro x hx
    have hi := ((tail_bound hm (norm_pos_iff.mpr hx)).1).mul_const (4*π*‖x‖)⁻¹
    refine hi.congr ?_
    filter_upwards with t
    unfold tail layer YukawaSource.kernel YukawaSource.radial
    rw [mul_inv]
    ring
  · intro x hx
    rw [layer_integral]
    exact (radial_bound hm (norm_pos_iff.mpr hx)).trans
      (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
        exact neg_nonpos.mpr (by positivity))))
  · simp only [mul_assoc]
    exact (inverse_power_integrable φ 2 (by decide)).const_mul _


theorem superposition (hm : 0 < m) (φ : 𝓢(Space, ℂ)) :
    (∫ x, ((4*π*‖x‖)⁻¹ * shape m ‖x‖) • φ x) =
      ∫ k, transform m (Q k) • (𝓕 φ) k := by
  rw [position hm,frequency hm]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have h : 0 ≤ mass m t := mul_nonneg (by positivity) (zero_lt_one.trans ht).le
  have he (k : Space) : Q k + (mass m t)^2 = YukawaSource.symbol (mass m t) k := rfl
  simp only [layer,pole,he,mul_smul,integral_smul,YukawaSource.fourier h]


end
end FromAxioms.Uehling
