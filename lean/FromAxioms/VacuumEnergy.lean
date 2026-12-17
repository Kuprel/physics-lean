import FromAxioms.VacuumExpansion

/-!
# Vacuum shifts, late expansion and a gravitational mass measurement

The background rate H parametrizes a solution. Its value is fixed by
the field equation at fixed Λ. The observables are computed from the
metric and its curvature. The regulator enters through an arbitrary
spacetime-constant term in the bare matter Lagrangian.
-/
namespace FromAxioms.VacuumEnergy
noncomputable section
open VacuumPulse VacuumExpansion VacuumSource Curvature Filter Set
open Schwarzschild (frame)
open scoped Topology

variable {G M H Λ χ : ℝ}

/-- A basis at a regular chart point. Its radial pair stays independent
even where the lapse vanishes. -/
def basis (f r s : ℝ) (hr : 0 < r) (hs : 0 < s) : Point ≃ₗ[ℝ] Point where
  toFun X := ![X 0 + X 1, (f*(X 0 + X 1) + X 1 - X 0)/2, X 2/r, X 3/(r*s)]
  invFun V := ![(1+f)*V 0/2 - V 1, (1-f)*V 0/2 + V 1, r*V 2, r*s*V 3]
  left_inv X := by
    funext i
    fin_cases i <;> simp <;> field_simp <;> ring
  right_inv X := by
    funext i
    fin_cases i <;> simp [hr.ne', hs.ne'] <;> field_simp <;> ring
  map_add' X Y := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' a X := by
    funext i
    fin_cases i <;> simp <;> ring

/-- The full smooth metric has Lorentzian signature at every chart point. -/
theorem lorentzian (G M H : ℝ) (x : Point) :
    ∃ e : Point ≃ₗ[ℝ] Point, ∀ X : Point,
      (∑ i, ∑ j, (metric G M H i j).val x * e X i * e X j) =
        -(X 0)^2 + (X 1)^2 + (X 2)^2 + (X 3)^2 := by
  let r := SphericalVacuum.R.val x
  let s := Schwarzschild.sine.val x
  have hr : 0 < r := Real.exp_pos _
  have hs : 0 < s := inv_pos.mpr (Real.cosh_pos _)
  refine ⟨basis ((lapseFn G M H).val x) r s hr hs, fun X => ?_⟩
  simp [Fin.sum_univ_four, metric, SphericalVacuum.metricF, basis]
  change -((lapseFn G M H).val x * (X 0 + X 1) * (X 0 + X 1)) +
      (X 0 + X 1) * _ + _ * (X 0 + X 1) + r^2 * (X 2/r) * (X 2/r) +
      r^2*s^2 * (X 3/(r*s)) * (X 3/(r*s)) = _
  field_simp
  ring

/-- On each positive-time slice there is matter strictly inside the
annulus, even though its interior and exterior are both empty. -/
theorem shell_nonempty (hH : 0 < H) (hM : 0 < M) {t : ℝ} (ht : 0 < t) :
    ∃ r > 0, 0 < (density M).val (atRadius (nullCoord H t r) r) := by
  have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨v, hv, he⟩ := exists_deriv_eq_slope _ zero_lt_one hs.continuous.continuousOn
    (hs.differentiable (by simp)).differentiableOn
  simp at he
  have hr := radius_pos hH (add_pos ht hv.1)
  refine ⟨shellRadius H t v, hr, ?_⟩
  rw [null_radius hH, density_value _ _ _ hr, he]
  positivity

/-- An example of a regulator with no finite vacuum energy limit. -/
def cutoffEnergy (K : ℝ) := ∫ k in (0 : ℝ)..K, k^3 / (4*Real.pi^2)

theorem quartic (K : ℝ) : cutoffEnergy K = K^4 / (16*Real.pi^2) := by
  rw [cutoffEnergy, intervalIntegral.integral_div, integral_pow]
  norm_num
  ring

theorem divergent : Tendsto cutoffEnergy atTop atTop := by
  simp_rw [show cutoffEnergy = fun K => K^4 / (16*Real.pi^2) from funext quartic]
  exact (tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).atTop_div_const (by positivity)

/-- The metric equation fixes Λ even for the pulse solution. Its vr
coefficient has gᵥᵣ = 1, so the value is unique. -/
theorem fixes_background (b : ℝ) :
    Equations frame (metric G M H) (inv G M H) phase (density M) Λ (8*Real.pi*G) b ↔
      Λ = 3*H^2 := by
  constructor
  · intro he
    have e := add_left_cancel (he.gravity.trans (solution G M H b).gravity.symm)
    have a := congrArg (fun P : Tensor F => (P 0 1).val 0) e
    change Λ * 1 = 3*H^2 * 1 at a
    simpa using a
  · rintro rfl
    exact solution G M H b

/-- A solution with its field-equation certificate at the specified bare
level. Both instruments below read the same metric. -/
structure State (G Λ b : ℝ) where
  g : Tensor F
  gi : Tensor F
  φ : F
  ρ : F
  solves : Equations frame g gi φ ρ Λ (8*Real.pi*G) b

def regulated (G M H : ℝ) (vac : ℝ → ℝ) (shift cutoff : ℝ) :
    State G (3*H^2) (vac cutoff + shift) where
  g := metric G M H
  gi := inv G M H
  φ := phase
  ρ := density M
  solves := (shift_iff _ _ _ _ _ _ _ _ _).mpr (solution G M H (vac cutoff))

variable (G M H : ℝ) (vac : ℝ → ℝ)

/-- Measurement after taking the late-time limit at fixed cutoff. -/
def lateRate (χ shift cutoff : ℝ) :=
  limUnder atTop (expansion (regulated G M H vac shift cutoff).g H χ)

/-- Curvature contrast with an empty preparation at the same parameters,
cutoff, shift and areal radius. -/
def contrast (shift cutoff v r : ℝ) :=
  let S := regulated G M H vac shift cutoff
  let E := regulated G 0 H vac shift cutoff
  sectional S.g S.gi (atRadius v r) - sectional E.g E.gi (atRadius v r)

/-- The exterior tidal signal itself is nonzero at every finite radius. -/
theorem exterior (shift cutoff : ℝ) {v r : ℝ} (hv : 1 ≤ v) (hr : 0 < r) :
    contrast G M H vac shift cutoff v r = 2*G*M/r^3 := by
  dsimp only [contrast, regulated]
  rw [curvature_value G M H v r hr, curvature_value G 0 H v r hr,
    Real.smoothTransition.one_of_one_le hv]
  ring

/-- Read the mass term on spheres v = 2, outside the pulse. The r³/2
factor extracts the usual geometrized spherical mass from the tidal field. -/
def charge (shift cutoff t : ℝ) :=
  let r := shellRadius H t 2
  r^3 / 2 * contrast G M H vac shift cutoff 2 r

def response (shift : ℝ) :=
  limUnder atTop (fun cutoff => limUnder atTop (charge G M H vac shift cutoff))

variable {G M H}

/-- Time first, then cutoff. Neither the shape nor the growth of the
bare vacuum term is restricted. -/
theorem rate (hH : 0 < H) (hχ : 0 < χ) (hball : H*χ < 1) (shift cutoff : ℝ) :
    lateRate G M H vac χ shift cutoff = H :=
  (expansion_limit G M hH hχ hball).limUnder_eq

theorem mass_limit (hH : 0 < H) (shift cutoff : ℝ) :
    Tendsto (charge G M H vac shift cutoff) atTop (𝓝 (G*M)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hr := radius_pos hH (show 0 < t + 2 by linarith)
  dsimp only [charge]
  rw [exterior G M H vac shift cutoff (by norm_num) hr]
  field_simp

theorem mass_response (hH : 0 < H) (shift : ℝ) :
    response G M H vac shift = G*M := by
  unfold response
  simp_rw [fun cutoff => (mass_limit (G := G) (M := M) vac hH shift cutoff).limUnder_eq]
  exact tendsto_const_nhds.limUnder_eq

/-- The target interval may be as small as a single positive point.
Choose the gravity parameter once, before quantifying over offsets. -/
theorem model {lo hi : ℝ} (hG : 0 < G) (hM : 0 < M)
    (hΛ : 0 < Λ) (hJ : Λ ∈ Icc lo hi) :
    ∃ H χ : ℝ, 0 < H ∧ 0 < χ ∧ H*χ < 1 ∧ 3*H^2 = Λ ∧ 3*H^2 ∈ Icc lo hi ∧
      (∀ t > 0, ∀ r > 0, r ∉ Icc (shellRadius H t 0) (shellRadius H t 1) →
        (density M).val (atRadius (nullCoord H t r) r) = 0) ∧
      (∀ t > 0, ∃ r > 0, 0 < (density M).val (atRadius (nullCoord H t r) r)) ∧
      (∀ x, 0 ≤ (density M).val x) ∧
      (∀ r > 0, (∫ v in (0 : ℝ)..1, 4 * Real.pi * r^2 * (density M).val (atRadius v r)) = M) ∧
      ∀ (vac : ℝ → ℝ) (shift : ℝ),
        (∀ cutoff, Equations frame (metric G M H) (inv G M H) phase (density M)
            Λ (8*Real.pi*G) (vac cutoff + shift) ∧
          Tendsto (expansion (metric G M H) H χ) atTop (𝓝 H) ∧
          (∀ v ≥ 1, ∀ r > 0, 0 < contrast G M H vac shift cutoff v r) ∧
          Tendsto (charge G M H vac shift cutoff) atTop (𝓝 (G*M))) ∧
        Tendsto (lateRate G M H vac χ shift) atTop (𝓝 H) ∧
        response G M H vac shift = G*M ∧ 0 < response G M H vac shift := by
  let H := Real.sqrt (Λ/3)
  have hH : 0 < H := Real.sqrt_pos.mpr (by positivity)
  have he : 3*H^2 = Λ := by
    rw [show H^2 = Λ/3 from Real.sq_sqrt (by positivity)]
    ring
  let χ := 1/(2*H)
  have hχ : 0 < χ := by unfold χ; positivity
  have hball : H*χ < 1 := by unfold χ; field_simp; linarith
  refine ⟨H, χ, hH, hχ, hball, he, he.symm ▸ hJ, fun _ ht => (localized M hH ht).2.2,
    fun _ ht => shell_nonempty hH hM ht, positive hM, total_mass M, ?_⟩
  intro vac shift
  refine ⟨fun cutoff => ⟨(fixes_background _).mpr he.symm, expansion_limit G M hH hχ hball,
    ?_, mass_limit vac hH shift cutoff⟩, ?_, mass_response vac hH shift, ?_⟩
  · intro v hv r hr
    rw [exterior G M H vac shift cutoff hv hr]
    positivity
  · exact tendsto_const_nhds.congr (fun cutoff => (rate vac hH hχ hball shift cutoff).symm)
  · rw [mass_response vac hH shift]
    exact mul_pos hG hM

end
end FromAxioms.VacuumEnergy
