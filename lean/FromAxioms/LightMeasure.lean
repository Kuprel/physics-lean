import FromAxioms.SpinWave

/-!
# Probability on the positive light cone

Use spatial momentum as the integration variable. The point of zero
energy is excluded throughout the change of variables. On this domain
the same Jacobian as for a massive shell gives the invariant weight
d³p/|p|. Integrability is preserved in both directions.
-/

namespace FromAxioms.LightMeasure
open Wigner SpinPoincare SpinFrame Matrix MeasureTheory
noncomputable section

abbrev Momentum := Fin 3 → ℝ
def domain : Set Momentum := {v | 0 < energyOf 0 v}

theorem measurable : MeasurableSet domain := by
  apply measurableSet_lt measurable_const
  apply Continuous.measurable
  unfold energyOf
  fun_prop

theorem domain_iff (v : Momentum) : v ∈ domain ↔ v ≠ 0 := by
  change 0 < energyOf 0 v ↔ v ≠ 0
  rw [energyOf,Real.sqrt_pos]
  constructor
  · rintro h rfl
    simp at h
  · intro h
    by_contra! e
    apply h
    funext i
    have x := sq_nonneg (v 0)
    have y := sq_nonneg (v 1)
    have z := sq_nonneg (v 2)
    change v i = 0
    fin_cases i <;> simp <;> nlinarith

/-- The value outside the domain does not enter any integral. -/
def point (v : Momentum) : Shell 0 := by
  classical
  exact if h : v ∈ domain then
    ⟨![energyOf 0 v,v 0,v 1,v 2],by simp [Wigner.interval,energyOf_sq]; ring,h⟩
  else lightRay

theorem coordinates {v : Momentum} (h : v ∈ domain) :
    (point v).momentum = ![energyOf 0 v,v 0,v 1,v 2] := by
  rw [point,dif_pos h]

theorem spatial_point {v : Momentum} (h : v ∈ domain) :
    spatial (point v).momentum = v := by
  rw [coordinates h]
  funext i
  fin_cases i <;> rfl

theorem mem (p : Shell 0) : spatial p.momentum ∈ domain := by
  show 0 < energyOf 0 (spatial p.momentum)
  rw [← Shell.energy_eq]
  exact p.energy_pos

theorem recover (p : Shell 0) : point (spatial p.momentum) = p := by
  apply Shell.ext
  rw [coordinates (mem p),← Shell.energy_eq]
  funext i
  fin_cases i <;> rfl

def flow (Λ : timeKeeping) (v : Momentum) (i : Fin 3) : ℝ :=
  toMatrix Λ i.succ 0 * energyOf 0 v + ∑ k : Fin 3, toMatrix Λ i.succ k.succ * v k

theorem flow_spatial (Λ : timeKeeping) {v : Momentum} (h : v ∈ domain) :
    flow Λ v = spatial (Λ • point v).momentum := by
  rw [smul_momentum,coordinates h]
  funext i
  fin_cases i <;>
    simp [flow,spatial,Matrix.mulVec,dotProduct,Fin.sum_univ_four,Fin.sum_univ_three] <;> ring

theorem maps (Λ : timeKeeping) {v : Momentum} (h : v ∈ domain) : flow Λ v ∈ domain :=
  (flow_spatial Λ h).symm ▸ mem (Λ • point v)

theorem moves (Λ : timeKeeping) {v : Momentum} (h : v ∈ domain) :
    point (flow Λ v) = Λ • point v := by rw [flow_spatial Λ h,recover]

theorem injective (Λ : timeKeeping) : Set.InjOn (flow Λ) domain := by
  intro v hv w hw e
  have f := congrArg point e
  rw [moves Λ hv,moves Λ hw,smul_left_cancel_iff] at f
  exact (spatial_point hv).symm.trans ((congrArg (fun p : Shell 0 => spatial p.momentum) f).trans
    (spatial_point hw))

theorem image (Λ : timeKeeping) : flow Λ '' domain = domain := by
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr (fun _ h => maps Λ h)) ?_
  intro v hv
  refine ⟨flow Λ⁻¹ v,maps _ hv,?_⟩
  rw [flow_spatial Λ (maps _ hv),moves _ hv,smul_inv_smul,spatial_point hv]

theorem jacobian (Λ : timeKeeping) {v : Momentum} (h : v ∈ domain) :
    HasFDerivAt (flow Λ) (fderiv ℝ (flow Λ) v) v ∧
      |(fderiv ℝ (flow Λ) v).det| = energyOf 0 (flow Λ v) / energyOf 0 v := by
  have time : energyOf 0 (flow Λ v) = toMatrix Λ 0 0 * energyOf 0 v
      + ∑ k : Fin 3, toMatrix Λ 0 k.succ * v k := by
    rw [flow_spatial Λ h,← Shell.energy_eq,smul_momentum,coordinates h]
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_four,Fin.sum_univ_three]
    ring
  obtain ⟨L,d,e⟩ := momentum_jacobian Λ (flow Λ) v h (maps Λ h) rfl time
  rw [d.fderiv]
  exact ⟨d,e⟩

def density (f : Shell 0 → ℝ) (v : Momentum) : ℝ := (energyOf 0 v)⁻¹ * f (point v)

theorem cancel (Λ : timeKeeping) (f : Shell 0 → ℝ) :
    Set.EqOn (fun v => |(fderiv ℝ (flow Λ) v).det| • density f (flow Λ v))
      (density (fun p => f (Λ • p))) domain := by
  intro v hv
  have h : 0 < energyOf 0 (flow Λ v) := maps Λ hv
  simp only [density,(jacobian Λ hv).2,moves Λ hv,smul_eq_mul]
  field_simp

theorem invariant (Λ : timeKeeping) (f : Shell 0 → ℝ) :
    (∫ v in domain, density (fun p => f (Λ • p)) v) = ∫ v in domain, density f v := by
  have e := integral_image_eq_integral_abs_det_fderiv_smul volume measurable
    (fun v h => (jacobian Λ h).1.hasFDerivWithinAt) (injective Λ) (density f)
  rw [image] at e
  rw [e]
  exact setIntegral_congr_fun measurable (cancel Λ f).symm

theorem integrable (Λ : timeKeeping) (f : Shell 0 → ℝ) :
    IntegrableOn (density (fun p => f (Λ • p))) domain ↔ IntegrableOn (density f) domain := by
  have e := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurable
    (fun v h => (jacobian Λ h).1.hasFDerivWithinAt) (injective Λ) (density f)
  rw [image] at e
  rw [e]
  exact integrableOn_congr_fun (cancel Λ f).symm measurable

/-- Squared norm per spatial momentum volume, in either helicity sign. -/
def weight (ψ : Shell 0 → ℂ) := density (fun p => ‖ψ p‖ ^ 2)

theorem transport (n : ℤ) (g : Lifted) (ψ : Shell 0 → ℂ) :
    weight (SpinWave.lightParticle n g ψ) =
    density (fun p => ‖ψ ((project g.linear⁻¹).1 • p)‖ ^ 2) := by
  unfold weight
  simp_rw [SpinWave.light_length]
  rfl

theorem probability (n : ℤ) (g : Lifted) (ψ : Shell 0 → ℂ) :
    (∫ v in domain, weight (SpinWave.lightParticle n g ψ) v) = ∫ v in domain, weight ψ v := by
  rw [transport]
  exact invariant (project g.linear⁻¹).1 (fun p => ‖ψ p‖ ^ 2)

theorem finite_probability (n : ℤ) (g : Lifted) (ψ : Shell 0 → ℂ) :
    IntegrableOn (weight (SpinWave.lightParticle n g ψ)) domain ↔ IntegrableOn (weight ψ) domain := by
  rw [transport]
  exact integrable (project g.linear⁻¹).1 (fun p => ‖ψ p‖ ^ 2)

end
end FromAxioms.LightMeasure
