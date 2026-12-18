import math.MaxwellReadings

/-!
# Excitation of both photon helicities

A single diagonal entry of a real test probes the first spinor component.
On the open momentum chart that component never vanishes. A conjugate
test on the other sheet reads out the squared norm of the emitted packet.
-/
namespace Theory.MaxwellReadings
noncomputable section
open MeasureTheory Filter Set Matrix SpinFrame MaxwellModes PhotonField
open scoped SchwartzMap ComplexConjugate InnerProductSpace

namespace DiagonalPulse

def phase (s : ℝ) (p : Point) (x : Four) :=
  let k := MassiveModes.momentum 0 (SpinorPackets.angle p) p.1
  Complex.exp (((s * (k ⬝ᵥ (Gauge.metric *ᵥ x)) : ℝ) : ℂ) * Complex.I)

def response (f : 𝓢(Four, ℂ)) (s : ℝ) (p : Point) :=
  ∫ x, f x * phase s p x

private theorem phase_space (s : ℝ) (p : Point) : Continuous (phase s p) := by
  unfold phase
  simp only [dotProduct,Matrix.mulVec]
  fun_prop

private theorem phase_momentum (s : ℝ) (x : Four) : Continuous fun p => phase s p x := by
  have k : Continuous fun p : Point => MassiveModes.momentum 0 (SpinorPackets.angle p) p.1 := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [MassiveModes.momentum,SpinorPackets.angle,SpectralBoost.energy] <;> fun_prop
  unfold phase
  simp only [dotProduct]
  fun_prop

private theorem continuous_response (f : 𝓢(Four, ℂ)) (s : ℝ) :
    Continuous (response f s) := by
  unfold response
  refine continuous_of_dominated (bound := fun x => ‖f x‖)
    (fun p => (f.continuous.mul (phase_space s p)).aestronglyMeasurable) ?_
    (f.integrable (μ := volume)).norm ?_
  · intro p
    exact ae_of_all _ fun x => by simp only [phase,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,le_refl]
  · exact ae_of_all _ fun x => continuous_const.mul (phase_momentum s x)

private theorem real_test (p : Point) :
    ∃ f : 𝓢(Four, ℂ), (∀ x, conj (f x) = f x) ∧ response f 1 p ≠ 0 := by
  by_contra! bad
  have h : ∀ᵐ x ∂volume, x ∈ (univ : Set Four) → phase 1 p x = 0 := by
    refine isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((phase_space 1 p).locallyIntegrable.locallyIntegrableOn univ) ?_
    intro g smooth compact _
    let f : 𝓢(Four, ℂ) :=
      (compact.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp smooth)
    have real (x : Four) : conj (f x) = f x := Complex.conj_ofReal (g x)
    simp only [Complex.real_smul]
    exact bad f real
  obtain ⟨x,hx⟩ := h.exists
  exact Complex.exp_ne_zero _ (hx (mem_univ x))

def pulse (b : Bool) (f : 𝓢(Four, ℂ)) : Test :=
  fun c i j => if c = b ∧ i = 0 ∧ j = 0 then f else 0

def gain (p : Point) : ℂ := ((Real.sqrt 2 : ℂ) * Real.sqrt p.1.1)^2

theorem pulse_on (b : Bool) (f : 𝓢(Four, ℂ)) (s : ℝ) (p : Point) :
    amplitude (pulse b f) b s p = response f s p * gain p := by
  cases b <;> simp [amplitude,pulse,trace,Matrix.mul_apply,Fin.sum_univ_two,fourier,
    strength,vecMulVec_apply,Pi.star_apply,sheet,PhotonPolarization.spinor,response,phase,gain,pow_two]

theorem pulse_off (b : Bool) (f : 𝓢(Four, ℂ)) (s : ℝ) (p : Point) :
    amplitude (pulse b f) (!b) s p = 0 := by
  cases b <;> simp [amplitude,pulse,trace,Matrix.mul_apply,Fin.sum_univ_two,fourier]

private theorem opposite (b : Bool) (f : 𝓢(Four, ℂ)) (real : ∀ x, conj (f x) = f x)
    (p : Point) :
    amplitude (pulse (!b) f) (!b) (-1) p = conj (amplitude (pulse b f) b 1 p) := by
  rw [pulse_on,pulse_on,map_mul,show conj (gain p) = gain p by simp [gain]]
  congr 1
  rw [response,response,← integral_conj]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp [phase,real,← Complex.exp_conj]

private theorem visible (f : 𝓢(Four, ℂ)) (h : response f 1 ((1,1),1/2) ≠ 0) :
    ¬ ∀ᵐ p ∂MaxwellPackets.μ, response f 1 p * gain p = 0 := by
  let U : Set Point := (Ioi 0 ×ˢ Ioi 0) ×ˢ Ioo 0 1
  have op : IsOpen U := (isOpen_Ioi.prod isOpen_Ioi).prod isOpen_Ioo
  have hμ : MaxwellPackets.μ = volume.restrict U := by
    unfold MaxwellPackets.μ VacuumModes.quadrant MaxwellPackets.angleMeasure SpinorPackets.angleMeasure
    rw [Measure.prod_restrict,Measure.prod_restrict,← Measure.volume_eq_prod,← Measure.volume_eq_prod]
  rw [hμ,ae_restrict_iff' op.measurableSet]
  intro zero
  have pos := (op.inter (isOpen_ne_fun (continuous_response f 1)
    (continuous_const (y := (0:ℂ))))).measure_pos volume
    ⟨((1,1),1/2),by norm_num [U],h⟩
  refine pos.ne' (measure_mono_null ?_ (ae_iff.mp zero))
  intro p hp bad
  have u : 0 < p.1.1 := hp.1.1.1
  exact mul_ne_zero hp.2 (show gain p ≠ 0 by
    simp only [gain,ne_eq,pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr u).ne')) (bad hp.1)

end DiagonalPulse

open DiagonalPulse

/-- Emission and absorption already imply a nonzero two-point signal
in either chosen helicity and zero emission in the other. -/
theorem detectable (D : Detector)
    (emission : ∀ f b, ∀ᵐ p ∂MaxwellPackets.μ, D.emit f b p = amplitude f b 1 p)
    (absorption : ∀ f y, D.absorb f y =
      ∑ b, ∫ p, amplitude f (!b) (-1) p * y b p ∂MaxwellPackets.μ)
    (b : Bool) : ∃ f g, D.emit f (!b) = 0 ∧ D.absorb g (D.emit f) ≠ 0 := by
  obtain ⟨f,real,h⟩ := real_test ((1,1),1/2)
  let u := pulse b f
  let v := pulse (!b) f
  have off : D.emit u (!b) = 0 := by
    apply Lp.ext
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 MaxwellPackets.μ).symm
    filter_upwards [emission u (!b)] with p hp
    exact hp.trans (pulse_off b f _ _)
  have on : D.emit u b ≠ 0 := by
    intro hz
    apply visible f h
    filter_upwards [emission u b,Lp.coeFn_zero ℂ 2 MaxwellPackets.μ] with p hp he
    rw [← pulse_on b,← hp,hz,he]
    rfl
  refine ⟨u,v,off,?_⟩
  have eq : D.absorb v (D.emit u) = ⟪D.emit u b,D.emit u b⟫_ℂ := by
    rw [absorption,Finset.sum_eq_single b,L2.inner_def]
    · apply integral_congr_ae
      filter_upwards [emission u b] with p hp
      rw [RCLike.inner_apply',hp]
      change amplitude (pulse (!b) f) (!b) (-1) p * _ = _
      rw [opposite b f real,mul_comm]
    · intro c _ hc
      have e : c = !b := by cases b <;> cases c <;> simp_all
      rw [e,off]
      apply integral_eq_zero_of_ae
      filter_upwards [Lp.coeFn_zero ℂ 2 MaxwellPackets.μ] with p hp
      rw [hp,Pi.zero_apply,mul_zero]
    · simp
  exact eq.trans_ne (mt inner_self_eq_zero.mp on)

end
end Theory.MaxwellReadings
