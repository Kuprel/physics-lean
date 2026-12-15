import FromAxioms.HeatEquation
import FromAxioms.Thermal

/-!
# Equilibrium variation and the content of the local heat law

A finite Gibbs reference state makes free energy stationary. The physical
identifications in the patch model are the boost energy and the entropy
per unit area. Here the variation parameter corresponds to squared affine
length and is extended through zero so that a two-sided variation is available.

Both existential formulations of the local heat law already encode all
null contractions of the field equation. They cannot be used as independent
arguments for it without justifying their thermodynamic inputs.
-/

namespace FromAxioms.LocalEquilibrium
open Filter Topology Real Horizon Raychaudhuri HeatEquation Thermal
noncomputable section

theorem stationary {ι : Type*} [Fintype ι] [Nonempty ι]
    (E : ι → ℝ) (p : ℝ → ι → ℝ) {T u v : ℝ} (ht : 0 < T)
    (prob : ∀ᶠ x in 𝓝 (0:ℝ), (∀ i, 0 ≤ p x i) ∧ ∑ i, p x i = 1)
    (eq : p 0 = gibbs E 1 T)
    (energy : HasDerivAt (fun x => meanEnergy E (p x)) u 0)
    (entropy : HasDerivAt (fun x => Shannon.shannon 1 (p x)) v 0) :
    u = T * v := by
  have h : IsLocalMin (fun x => meanEnergy E (p x) - T * Shannon.shannon 1 (p x)) 0 := by
    filter_upwards [prob] with x hx
    rw [eq]
    linarith only [(gibbs_energy_bound E (p x) one_pos ht hx.1 hx.2).1]
  exact sub_eq_zero.mp (h.hasDerivAt_eq_zero (energy.sub (entropy.const_mul T)))

def NullBalance (R T : Form) (G : ℝ) :=
  ∀ k, IsLightRay k → quad R k = 8 * π * G * quad T k

variable {R T : Form} {ℏ G κ : ℝ}

theorem local_iff (hh : ℏ ≠ 0) (hg : G ≠ 0) (hk : κ ≠ 0) :
    LocalLaw R T ℏ G κ ↔ NullBalance R T G := by
  constructor
  · rintro ⟨θ,f,h₀,hd,hc,hf,ht,hl⟩ k h
    have rel := clausius_with_quarter_area _ _ _ _ _ _ (h₀ k h) (hd k h)
      (hc k h) (ht k h) hk hh hg (hl k h)
    rwa [hf k h, eq_comm] at rel
  · intro h
    refine ⟨fun k s => -quad R k * s, fun k _ => quad T k,
      fun _ _ => mul_zero _, fun k _ => ?_, fun _ _ => Eventually.of_forall fun _ => ?_,
      fun _ _ => rfl, fun _ _ => Eventually.of_forall fun _ => continuousAt_const, ?_⟩
    · simpa using (hasDerivAt_id' (0:ℝ)).const_mul (-quad R k)
    · fun_prop
    · intro k hlight
      refine Eventually.of_forall (clausius_holds_in_linear_model _ _ _ _ _ ?_)
      rw [h k hlight]
      have := pi_ne_zero
      field_simp
      ring

/-- Agreement to second order for the determinant of the actual Jacobi matrix. -/
theorem area_iff (hh : ℏ ≠ 0) (hg : G ≠ 0) (hk : κ ≠ 0) :
    AreaLaw R T ℏ G κ ↔ NullBalance R T G := by
  constructor
  · exact fun H k h => (area_relation _ _ _ _ _ hh hg hk H k h).symm
  intro h k hl
  let ρ := quad R k
  have hd := Eventually.of_forall (f := 𝓝 (0:ℝ)) (model_deviation ρ)
  have hj : (modelJ ρ 0).det = 1 := by simp [modelJ]
  have hc : ∀ᶠ s in 𝓝 (0:ℝ), ContinuousAt (fun _ : ℝ => quad T k) s :=
    Eventually.of_forall fun _ => continuousAt_const
  refine ⟨modelJ ρ, modelJ' ρ, modelK ρ, fun _ => quad T k, hd, hj, model_parallel ρ,
    model_tidal ρ, rfl, hc, ?_⟩
  have ha := true_area_limit _ _ _ hd (model_det ρ) (model_parallel ρ)
  have he := (heat_limit κ _ hc).sub
    ((ha.const_mul (1 / (4 * ℏ * G))).const_mul (ℏ * κ / (2 * π)))
  have e : κ * quad T k / 2 - ℏ * κ / (2 * π) *
      (1 / (4 * ℏ * G) * ((modelK ρ 0).trace * (modelJ ρ 0).det / 2)) = 0 := by
    rw [hj, model_tidal, show ρ = _ from h k hl]
    have := pi_ne_zero
    field_simp
    ring
  rw [e] at he
  refine he.congr' (Eventually.of_forall fun ε => ?_)
  ring

theorem field_iff (hR : R.IsSymm) (hT : T.IsSymm)
    (hh : ℏ ≠ 0) (hg : G ≠ 0) (hk : κ ≠ 0) :
    AreaLaw R T ℏ G κ ↔ ∃ f : ℝ, R - (8 * π * G) • T = f • eta :=
  (area_iff hh hg hk).trans (light_ray_relation_iff _ _ hR hT _)

/-- Match the two leading variations separately to a finite thermal system
on each ray. Neither the Clausius equality nor Einstein is a premise. -/
theorem of_patches (hh : 0 < ℏ) (hg : 0 < G) (hk : 0 < κ)
    (patch : ∀ k, IsLightRay k →
      ∃ (n : ℕ) (E : Fin (n+1) → ℝ) (p : ℝ → Fin (n+1) → ℝ),
        (∀ᶠ x in 𝓝 (0:ℝ), (∀ i, 0 ≤ p x i) ∧ ∑ i, p x i = 1) ∧
        p 0 = gibbs E 1 (ℏ * κ / (2 * π)) ∧
        HasDerivAt (fun x => meanEnergy E (p x)) (κ * quad T k / 2) 0 ∧
        HasDerivAt (fun x => Shannon.shannon 1 (p x))
          (1 / (4 * ℏ * G) * (quad R k / 2)) 0) :
    LocalLaw R T ℏ G κ ∧ AreaLaw R T ℏ G κ := by
  have hn : NullBalance R T G := by
    intro k hl
    obtain ⟨n,E,p,prob,eq,he,hs⟩ := patch k hl
    have h := stationary E p (by positivity) prob eq he hs
    have := pi_pos
    field_simp at h
    linarith
  exact ⟨(local_iff hh.ne' hg.ne' hk.ne').mpr hn, (area_iff hh.ne' hg.ne' hk.ne').mpr hn⟩

end
end FromAxioms.LocalEquilibrium
