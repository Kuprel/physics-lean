import math.MassResponse
import math.PhotonMixture
import math.PhotonGap

/-!
# The photon mass atom can persist at a continuum threshold

The vector obtained by one real field insertion has an isolated
zero-mass contribution. Adding the corresponding two-photon vector
can eliminate every gap in squared mass while leaving the measured
weight at zero unchanged. Only a vertical limit is asserted for the
combined vector.
-/
namespace Theory.MaxwellReadings.Radiation
noncomputable section
open MeasureTheory Set Filter Topology JointMomentum IsolatedMass
open scoped InnerProductSpace

theorem massless_pole (f : realTests) (hf : single f ≠ 0) :
    0 < (massLaw (single f)).real {0} ∧
    AnalyticAt ℂ (regular (massLaw (single f)) 0) 0 ∧
    Tendsto (fun z : ℂ => z * propagator (massLaw (single f)) z)
      (𝓝[≠] 0) (𝓝 ((‖single f‖ : ℂ)^2)) := by
  have c : connected ground (single f) = single f := by
    rw [connected,single_orthogonal,zero_smul,sub_zero]
  have gap : Gap (massLaw (single f)) 0 1 := by
    unfold Gap
    rw [ae_restrict_iff' (measurableSet_singleton _).compl]
    have h : ∀ᵐ t ∂massLaw (single f), t = 0 :=
      (ae_map_iff IsolatedMass.measurable.aemeasurable (measurableSet_singleton _)).mpr (mass_zero f)
    filter_upwards [h] with t ht e
    exact False.elim (e ht)
  have r : law evolution (single f) =
      (law evolution (single f)).restrict (square ⁻¹' {0}) :=
    (Measure.restrict_eq_self_of_ae_mem (mass_zero f)).symm
  have p := IsolatedMass.pole (s := 0) (data evolution) ground (single f) (single f)
    (by rw [c]; exact r) hf zero_lt_one (by rw [c]; exact gap)
  simp only [c,Complex.ofReal_zero,sub_zero] at p
  exact p.2

theorem vertical_weight (f : realTests) (s : ℝ) :
    Tendsto (vertical (massLaw (pulseState f)) s) (𝓝[>] 0)
      (𝓝 (if s = 0 then (‖single f‖ : ℂ)^2 else 0)) := by
  have t := vertical_limit (massLaw (pulseState f)) s
  rw [mass_atom] at t
  by_cases e : s = 0 <;> simpa [e] using t

theorem threshold :
    ∃ f : realTests, ⟪ground,pulseState f⟫_ℂ = 0 ∧
      0 < (massLaw (pulseState f)).real {0} ∧
      (∀ δ : ℝ, 0 < δ → ¬ Gap (massLaw (pulseState f)) 0 δ) ∧
      Tendsto (vertical (massLaw (pulseState f)) 0) (𝓝[>] 0)
        (𝓝 ((‖single f‖ : ℂ)^2)) := by
  obtain ⟨f,h⟩ := soft_photons
  let v : SpinFrame.Four := ![1,0,0,0]
  have obs : FutureSpectrum.Observer v := by simp [FutureSpectrum.Observer,v,Wigner.interval]
  have a := (h 1 zero_lt_one).2 v obs
  have pos : 0 < law evolution (single f) univ :=
    a.1.trans_le (measure_mono (subset_univ _))
  refine ⟨f,pulse_orthogonal f,?_,?_,by simpa using vertical_weight f 0⟩
  · rw [mass_atom,if_pos rfl,← show (law evolution (single f)).real univ = ‖single f‖^2
      from (data evolution).mass _]
    exact ENNReal.toReal_pos pos.ne' (measure_ne_top _ _)
  · intro δ hd g
    have u : 0 < massLaw (pulseState f) (Ioo 0 δ) := by
      rw [pulse_mass,Measure.add_apply]
      exact (h δ hd).1.trans_le le_add_self
    unfold Gap at g
    rw [ae_restrict_iff' (measurableSet_singleton _).compl] at g
    apply u.ne'
    apply measure_mono_null _ (ae_iff.mp g)
    intro t ht b
    have r := b (show t ∉ ({0} : Set ℝ) from ht.1.ne')
    rw [sub_zero,abs_of_pos ht.1] at r
    exact ht.2.not_ge r

end
end Theory.MaxwellReadings.Radiation
