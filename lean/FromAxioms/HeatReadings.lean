import FromAxioms.RadiationReadings
import FromAxioms.RindlerReadings

/-!
# Thermal measurements on rays and local horizons

The fractional changes use one clock for the temperature and the
Doppler factor. A separate brightness measurement selects the cut.
For a horizon the rates are for individual transitions. Two independent
limits identify the entropy and energy readouts on each short pencil.
-/
namespace FromAxioms
noncomputable section
open Filter Topology Real Set RadiationFluid SourceNode Raychaudhuri

namespace HeatReadings

def follows (f clock : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), |f (t+h) / f t - 1| ≤ clock (t+h) - clock t

def brightness (P : Profile) (t : ℝ) := pressure P.a (P.temp t) * P.omega t ^ 2

/-- At the reference preparation the two counted transitions balance.
Their rate ratio is measured independently of the preparation. -/
def rates (A : RindlerReadings.Probe) (T : ℝ) : Prop :=
  ∃ j, ∀ i, ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ A.p 0 i * u = A.p 0 j * v ∧
    u / v = exp ((A.energy i - A.energy j)/T)

end HeatReadings
open HeatReadings

structure SourceNode.A19.radiationScan (P : Profile) (ℏ L : ℝ) : Prop where
  coefficient : 0 < P.a
  warm : ∀ t ∈ Icc 0 L, 0 < P.temp t
  unit : ∀ t ∈ Icc 0 L, Horizon.quad Horizon.eta (P.u t) = -1
  future : ∀ t ∈ Icc 0 L, P.u t 0 < 0
  smooth : ∀ t ∈ Icc 0 L, DifferentiableAt ℝ P.temp t ∧ DifferentiableAt ℝ P.u t
  timing : ∃ clock : ℝ → ℝ, ∀ t ∈ Ioo 0 L,
    HasDerivAt clock (P.temp t * P.omega t / ℏ) t ∧
    follows P.temp clock t ∧ follows P.omega clock t

structure SourceNode.A19.radiationWindow (P : Profile) (ℏ L : ℝ) : Prop where
  floor : ∃ w : ℝ, 0 < w ∧ ℏ < π * L * w ∧ ∀ t ∈ Ioo 0 L, w ≤ P.temp t * P.omega t
  comparison : ∀ t ∈ Ioo 0 L, ∀ u ∈ Ioo 0 t, brightness P t ≤ 2 * brightness P u

def SourceNode.A19.localHorizon (ℏ η κ : ℝ) (θ F : ℝ → ℝ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ A : ℕ → RindlerReadings.Probe,
    (∀ n, rates (A n) (ℏ * κ / (2 * π))) ∧
    Tendsto (fun n => deriv (A n).info 0) atTop (𝓝 (η * areaChange θ ε)) ∧
    Tendsto (fun n => deriv (A n).change 0) atTop (𝓝 (heat κ F ε))

namespace HeatReadings
variable {P : Profile} {ℏ L G η κ : ℝ}

theorem tracking {f clock : ℝ → ℝ} {t : ℝ} (hf : 0 < f t) (h : follows f clock t) :
    RadiationReadings.tracking f clock t := by
  filter_upwards [h] with r hr
  rw [div_sub_one hf.ne', abs_div,abs_of_pos hf,div_le_iff₀ hf] at hr
  exact hr.trans_eq (mul_comm _ _)

theorem radiation_profile (hh : 0 < ℏ) (h : A19.radiationScan P ℏ L) : P.Slow ℏ L := by
  obtain ⟨clock,test⟩ := h.timing
  apply RadiationReadings.radiation_profile hh
  refine ⟨h.coefficient,h.warm,h.unit,h.future,h.smooth,clock,fun t ht => ?_⟩
  obtain ⟨d,temp,omega⟩ := test t ht
  have ht' := Ioo_subset_Icc_self ht
  exact ⟨d,tracking (h.warm t ht') temp,
    tracking (frequency_pos (h.unit t ht') (h.future t ht')) omega⟩

theorem intensity (P : Profile) (t : ℝ) : P.energy t = 4 * brightness P t := by
  rw [Profile.energy, Profile.tensor, null_energy]
  unfold brightness Profile.omega pressure entropyDensity
  ring

theorem radiation_cut (hh : 0 < ℏ) (h : A19.radiationWindow P ℏ L) : ∃ c, Cut P ℏ L c := by
  apply RadiationReadings.radiation_cut hh
  refine ⟨h.floor,fun t ht u hu => ?_⟩
  rw [intensity,intensity]
  linarith [h.comparison t ht u hu]

theorem entropy_bounds {O : Optics} (hh : 0 < ℏ) (hg : 0 < G)
    (s : A19.radiationScan P ℏ L) (w : A19.radiationWindow P ℏ L)
    (e : Propagation O L) (source : Sourced O P G L) :
    ∃ c, Cut P ℏ L c ∧ ((O.beam P).fromCut c).Conditions G ℏ (L-c) ∧
      0 < ((O.beam P).fromCut c).entropy (L-c) ∧
      ((O.beam P).fromCut c).entropy (L-c) ≤ ((O.J c).det - (O.J L).det) / (4 * (G * ℏ)) := by
  obtain ⟨c,hc⟩ := radiation_cut hh w
  have slow := radiation_profile hh s
  exact ⟨c,hc,hc.conditions e source slow hg hh,hc.entropy_bounds e source slow hg hh⟩

theorem thermal {A : RindlerReadings.Probe} {T : ℝ} (ht : T ≠ 0) (h : rates A T) :
    A.thermal T := by
  obtain ⟨j,hj⟩ := h
  refine ⟨j,fun i => ?_⟩
  obtain ⟨u,v,_,hv,bal,r⟩ := hj i
  have ratio : A.p 0 j / A.p 0 i = u / v := by
    rw [div_eq_div_iff (A.pos 0 i).ne' hv.ne',bal.symm,mul_comm]
  rw [ratio,r,Real.log_exp,mul_div_cancel₀ _ ht]

theorem pencils {θ F : ℝ → ℝ} (hh : ℏ ≠ 0) (hk : κ ≠ 0) (h : A19.localHorizon ℏ η κ θ F) :
    RindlerReadings.pencils ℏ η κ θ F := by
  filter_upwards [h] with ε probe
  obtain ⟨A,r,s,q⟩ := probe
  exact ⟨A,fun n => thermal (div_ne_zero (mul_ne_zero hh hk) (by positivity)) (r n),s,q⟩

theorem jacobson_heat_law {θ F : ℝ → ℝ} (hh : ℏ ≠ 0) (hk : κ ≠ 0)
    (h : A19.localHorizon ℏ η κ θ F) : PremiseLinks.LocalHeat ℏ η κ θ F :=
  RindlerReadings.jacobson_heat_law (pencils hh hk h)

open Horizon

theorem einstein
    (R T : Matrix (Fin 4) (Fin 4) ℝ) (hR : R.IsSymm) (hT : T.IsSymm)
    (ℏ η κ : ℝ) (hh : ℏ ≠ 0) (hη : η ≠ 0) (hκ : κ ≠ 0)
    (J V K : (Fin 4 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (F : (Fin 4 → ℝ) → ℝ → ℝ)
    (dev : ∀ k, IsLightRay k → ∀ᶠ s in 𝓝 (0:ℝ), Deviation (J k) (V k) (K k) s)
    (det : ∀ k, IsLightRay k → (J k 0).det ≠ 0)
    (par : ∀ k, IsLightRay k → deformation (J k) (V k) 0 = 0)
    (trace : ∀ k, IsLightRay k → (K k 0).trace = quad R k)
    (stress : ∀ k, IsLightRay k → F k 0 = quad T k)
    (cont : ∀ k, IsLightRay k → ∀ᶠ s in 𝓝 (0:ℝ), ContinuousAt (F k) s)
    (lab : ∀ k, IsLightRay k → A19.localHorizon ℏ η κ (expansion (J k) (V k)) (F k)) :
    ∃ f : ℝ, R + f • Horizon.eta = (8 * π * (1 / (4 * ℏ * η))) • T :=
  PremiseLinks.einstein_from_local_heat R T hR hT ℏ η κ hh hη hκ J V K F
    dev det par trace stress cont (fun k hk => jacobson_heat_law hh hκ (lab k hk))

end HeatReadings
end
end FromAxioms
