import FromAxioms.RegularPacket

/-!
# Uniform variation of a momentum density

An estimate on all projection norms gives an almost-everywhere estimate
on densities, by testing the two Radon–Nikodym derivatives on all sets
of finite invariant measure.
-/

namespace FromAxioms.DensityControl
open MeasureTheory Filter Topology Wigner SpinFrame SpinPoincare
open SharpMass ShellDensity MomentumProjection HaarOrbit RegularPacket
open scoped ENNReal
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : SharpMass.Action H} {h : Eligible U} (O : Orbit h)

def value (x : H) (p : Four) := (O.density x p).toReal

omit [CompleteSpace H] in
theorem measurable (x : H) : Measurable (value O x) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

omit [CompleteSpace H] in
theorem compare (x y : H) {c : ℝ} (nn : 0 ≤ c)
    (b : ∀ s, MeasurableSet s → O.ρ s ≠ ∞ →
      ((data h).μ x).real s ≤ ((data h).μ y).real s + c * O.ρ.real s) :
    ∀ᵐ p ∂O.ρ, value O x p ≤ value O y p + c := by
  let F := fun p => O.density y p + ENNReal.ofReal c
  have e : O.density x ≤ᵐ[O.ρ] F := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (show Measurable (O.density x) from
      Measure.measurable_rnDeriv _ _)
    intro s hs fin
    unfold F
    rw [lintegral_add_left (show Measurable (O.density y) from Measure.measurable_rnDeriv _ _),
      setLIntegral_const,← withDensity_apply _ hs,← withDensity_apply _ hs,O.distribution,
      O.distribution,← ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness),
      ENNReal.toReal_add (measure_ne_top _ _) (by finiteness),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal nn]
    exact b s hs fin.ne
  filter_upwards [e,Measure.rnDeriv_ne_top ((data h).μ y) O.ρ] with p a fin
  change O.density y p ≠ ∞ at fin
  change O.density x p ≤ O.density y p + ENNReal.ofReal c at a
  have r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin,ENNReal.ofReal_ne_top⟩) a
  rwa [ENNReal.toReal_add fin ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal nn] at r

theorem variation {x y : H} {b c : ℝ} (bb : 0 ≤ b) (cc : 0 ≤ c)
    (bx : Controls O x b) (by' : Controls O y b) (d : Controls O (x-y) c) :
    ∀ᵐ p ∂O.ρ, dist (value O x p) (value O y p) ≤ c * (2*b) := by
  have est (s : Set Four) (hs : MeasurableSet s) (fin : O.ρ s ≠ ∞) :
      |((data h).μ x).real s - ((data h).μ y).real s| ≤ c * (2*b) * O.ρ.real s := by
    have diff := d s hs fin
    rw [map_sub] at diff
    rw [← sq_norm _ hs,← sq_norm _ hs,← Real.sq_sqrt
      (show 0 ≤ O.ρ.real s from measureReal_nonneg)]
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),mul_comm]
    have a := (abs_norm_sub_norm_le _ _).trans diff
    have t := add_le_add (bx s hs fin) (by' s hs fin)
    refine (mul_le_mul a t (by positivity) (by positivity)).trans_eq ?_
    ring
  have u := compare O x y (c := c * (2*b)) (by positivity) fun s hs fin =>
    by linarith [(abs_le.mp (est s hs fin)).2]
  have v := compare O y x (c := c * (2*b)) (by positivity) fun s hs fin =>
    by linarith [(abs_le.mp (est s hs fin)).1]
  filter_upwards [u,v] with p a e
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith

omit [CompleteSpace H] in
theorem transformed (A : Spinor) (x : H) :
    ∀ᵐ p ∂O.ρ, value O (R U A x) p = value O x (move A⁻¹ p) := by
  let f := O.density x ∘ move A⁻¹
  have m : Measurable f :=
    (Measure.measurable_rnDeriv _ _).comp (move A⁻¹).continuous.measurable
  have eq : O.ρ.withDensity (O.density (R U A x)) = O.ρ.withDensity f := by
    rw [O.distribution,R,SharpMass.covariance,← O.distribution x]
    ext s hs
    rw [Measure.map_apply (move _).continuous.measurable hs, withDensity_apply _ hs,
      withDensity_apply _ ((move _).continuous.measurable hs)]
    have k := setLIntegral_map (μ := O.ρ) hs m (move A).continuous.measurable
    rw [show O.ρ.map (move A) = O.ρ from (O.inv A).map_eq] at k
    rw [k]
    have e (p : Four) : f (move A p) = O.density x p := by
      have a := move_cancel A⁻¹ p
      rw [inv_inv] at a
      rw [show f (move A p) = O.density x _ from rfl,a]
    simp_rw [e]
    rfl
  have fin : ∫⁻ p, O.density (R U A x) p ∂O.ρ ≠ ∞ := by
    rw [← Measure.restrict_univ (μ := O.ρ),← withDensity_apply _ MeasurableSet.univ, O.distribution]
    exact measure_ne_top _ _
  filter_upwards [(withDensity_eq_iff (Measure.measurable_rnDeriv _ _).aemeasurable
    m.aemeasurable fin).mp eq] with p hp
  exact congrArg ENNReal.toReal hp

theorem control_motion {x : H} {c : ℝ} (b : Controls O x c) (A : Spinor) :
    Controls O (R U A x) c := by
  intro s hs fin
  have m := (move A).continuous.measurable hs
  have e : O.ρ (move A ⁻¹' s) = O.ρ s := (O.inv A).measure_preimage hs.nullMeasurableSet
  have k := b _ m (by rwa [e])
  rw [R,Imprimitivity.covariant,LinearIsometryEquiv.norm_map]
  rw [Measure.real_def,e] at k
  exact k

theorem regular_estimate {x : H} (a : Regular O x) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ A : Spinor in 𝓝 1, ∀ᵐ p ∂O.ρ,
      dist (value O x (move A p)) (value O x p) < ε := by
  obtain ⟨⟨b,hb,v⟩,small⟩ := a
  let c := ε / (2 * b + 1)
  have hc : 0 < c := by unfold c; positivity
  have lt : c * (2 * b) < ε := by
    have e : c * (2*b+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  have u := (continuousAt_inv (x := (1:Spinor))).tendsto
  rw [inv_one] at u
  filter_upwards [u.eventually (small c hc)] with A ha
  filter_upwards [variation O hb hc.le (control_motion O v A⁻¹) v ha,
    transformed O A⁻¹ x] with p d e
  rw [inv_inv] at e
  rw [← e]
  exact d.trans_lt lt
end
end FromAxioms.DensityControl
