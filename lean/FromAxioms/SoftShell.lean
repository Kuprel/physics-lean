import FromAxioms.WardResidue
import FromAxioms.Emission

/-!
# The on-shell Ward identity for vector-valued external states

The state space can carry spin and degenerate modes. Project onto the
part of the equation that vanishes at the hard momentum. Continuity of
the states along the mass shell forces the projected derivative of the
kinetic operator to be normal to that shell. The longitudinal identity
then determines the projected current at zero transfer, including its
contraction with a complex polarization.
-/

namespace FromAxioms.SoftShell
noncomputable section
open Forces QEDScattering HigherSpin TreePoles Emission Filter Topology

/-- Lift any tangent direction to a curve on the exact mass shell.
The null direction v provides the transverse coordinate. -/
theorem tangent {p v : Four} (null : minkowski v v = 0) (away : minkowski p v ≠ 0)
    (a : Four) :
    ∃ k : ℝ → Four, k 0 = 0 ∧
      HasDerivAt k (a - (minkowski p a / minkowski p v) • v) 0 ∧
      ∀ᶠ t in 𝓝 0, minkowski (p + k t) (p + k t) = minkowski p p := by
  let d := fun t : ℝ => minkowski p v + t * minkowski a v
  let c := fun t : ℝ => (t * minkowski p a + t^2 * (minkowski a a / 2)) / d t
  have ht := hasDerivAt_id' (0 : ℝ)
  have hd : HasDerivAt d (minkowski a v) 0 := by
    simpa [d] using (ht.mul_const (minkowski a v)).const_add (minkowski p v)
  have hd0 : d 0 ≠ 0 := by simpa [d] using away
  have hc : HasDerivAt c (minkowski p a / minkowski p v) 0 := by
    have h := ((ht.mul_const (minkowski p a)).add
      ((ht.pow 2).mul_const (minkowski a a / 2))).div hd hd0
    convert! h using 1
    simp [d]
    field_simp
  refine ⟨fun t => t • a - c t • v, by simp [c], ?_, ?_⟩
  · simpa using! (ht.smul_const a).sub (hc.smul_const v)
  filter_upwards [hd.continuousAt.eventually_ne hd0] with t hn
  have h : c t * (minkowski p v + t * minkowski a v) =
      t * minkowski p a + t^2 * (minkowski a a / 2) := div_mul_cancel₀ _ hn
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, minkowski_symm v p, minkowski_symm v a,
    minkowski_symm a p, null]
  linear_combination -2 * h

abbrev Op (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] := X →L[ℂ] X

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {D : Four → Op X} {P : Op X} {u : X} {p v : Four}

/-- D acts at momentum p + k. The state need only have a continuous
extension from the shell. No derivative of a choice of spin basis occurs. -/
structure Shell (D : Four → Op X) (P : Op X) (p : Four) (u : X) : Prop where
  smooth : DifferentiableAt ℝ D 0
  annihilate : ∀ x, P (D 0 x) = 0
  states : ∃ U : Four → X, ContinuousAt U 0 ∧ U 0 = u ∧
    ∀ᶠ k in 𝓝 0, minkowski (p + k) (p + k) = minkowski p p → D k (U k) = 0

theorem Shell.on_shell (h : Shell D P p u) : D 0 u = 0 := by
  obtain ⟨U, _, rfl, hu⟩ := h.states
  exact hu.self_of_nhds (by simp)

theorem projected (h : Shell D P p u) {k : ℝ → Four} {a : Four}
    (k0 : k 0 = 0) (hk : HasDerivAt k a 0)
    {U : Four → X} (hu : ContinuousAt U 0) :
    Tendsto (fun t : ℝ => t⁻¹ • P (D (k t) (U (k t)))) (𝓝[≠] 0)
      (𝓝 (P (fderiv ℝ D 0 a (U 0)))) := by
  have hd := (h.smooth.hasFDerivAt.comp_hasDerivAt_of_eq 0 hk k0.symm).tendsto_slope_zero
  have ht : Tendsto k (𝓝[≠] 0) (𝓝 0) := by
    simpa [k0] using hk.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have ev : Continuous (fun z : Op X × X => P (z.1 z.2)) := by fun_prop
  apply ((ev.tendsto _).comp (hd.prodMk_nhds (hu.tendsto.comp ht))).congr'
  filter_upwards with t
  simp only [Function.comp_apply, zero_add, k0, smul_apply,
    sub_apply, ContinuousLinearMap.map_smul_of_tower,
    map_sub, h.annihilate, sub_zero]

theorem normal (h : Shell D P p u) (null : minkowski v v = 0)
    (away : minkowski p v ≠ 0) (a : Four) :
    P (fderiv ℝ D 0 a u) =
      (minkowski p a / minkowski p v) • P (fderiv ℝ D 0 v u) := by
  obtain ⟨k, k0, hk, he⟩ := tangent null away a
  obtain ⟨U, hu, rfl, hu'⟩ := h.states
  have ht : Tendsto k (𝓝 0) (𝓝 0) := k0 ▸ hk.continuousAt.tendsto
  have hz : P (fderiv ℝ D 0 (a - (minkowski p a / minkowski p v) • v) (U 0)) = 0 := by
    apply tendsto_nhds_unique (projected h k0 hk hu)
    apply tendsto_const_nhds.congr'
    filter_upwards [(he.and (ht.eventually hu')).filter_mono nhdsWithin_le_nhds] with t hh
    rw [hh.2 hh.1, map_zero, smul_zero]
  simpa only [map_sub, map_smul, smul_apply, sub_apply,
    ContinuousLinearMap.map_smul_of_tower, sub_eq_zero] using hz

/-- A longitudinal insertion is a change of the incident state by ρ.
For a higher-rank current the remaining polarization slots are fixed. -/
structure Ward (D : Four → Op X) (u : X) (c : ℂ) (J : Four → V →L[ℂ] X) : Prop where
  regular : ∀ a, ContinuousAt (fun k => J k (vec a)) 0
  longitudinal : ∃ ρ : Four → X, ContinuousAt ρ 0 ∧ ρ 0 = c • u ∧
    ∀ᶠ k in 𝓝 0, J k (vec k) = D k (ρ k)

variable {c : ℂ} {J : Four → V →L[ℂ] X}

theorem real_current (h : Shell D P p u) (w : Ward D u c J) (a : Four) :
    P (J 0 (vec a)) = c • P (fderiv ℝ D 0 a u) := by
  obtain ⟨ρ, hρ, h0, hw⟩ := w.longitudinal
  have ha : HasDerivAt (fun t : ℝ => t • a) a 0 := by
    simpa using! (hasDerivAt_id' (0 : ℝ)).smul_const a
  have hd := projected h (by simp : (fun t : ℝ => t • a) 0 = 0) ha hρ
  rw [h0, map_smul, map_smul] at hd
  have ht := WardResidue.approach a
  apply tendsto_nhds_unique ((P.continuous.tendsto _).comp ((w.regular a).tendsto.comp ht))
  apply hd.congr'
  filter_upwards [ht.eventually hw, self_mem_nhdsWithin] with t ht' hn
  have hv : vec (t • a) = t • vec a := by ext i; simp [vec, Complex.real_smul]
  rw [← ht', hv, ContinuousLinearMap.map_smul_of_tower,
    ContinuousLinearMap.map_smul_of_tower, inv_smul_smul₀ (show t ≠ 0 from hn)]
  rfl

/-- Only the longitudinal Ward identity and the on-shell equation
are needed to recover the transverse residue. -/
theorem current (h : Shell D P p u) (w : Ward D u c J) (null : minkowski v v = 0)
    (away : minkowski p v ≠ 0) (e : V) :
    P (J 0 e) = (c * mink (vec p) e / (minkowski p v : ℂ)) • P (fderiv ℝ D 0 v u) := by
  let a : Four := fun i => (e i).re
  let b : Four := fun i => (e i).im
  have he : e = vec a + Complex.I • vec b := by
    funext i
    simpa [a, b, vec, mul_comm] using (Complex.re_add_im (e i)).symm
  rw [he, map_add, map_smul, map_add, map_smul, real_current h w, real_current h w,
    normal h null away a, normal h null away b, mink_add_smul, dot, dot,
    ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, smul_smul, ← add_smul]
  push_cast
  congr 1
  ring

end
end FromAxioms.SoftShell
