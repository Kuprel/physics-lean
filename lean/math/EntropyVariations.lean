import math.PhysicalInputs

/-!
# Three entropy calculations and the physical data they require

The first uses positivity of relative entropy along a two-sided
variation. The rotating black-hole calculation determines entropy
from the first law along one ray. The replica calculation allows a
varying extremal length and a stationary bulk remainder.
-/
namespace Theory.EntropyVariations
noncomputable section
open Filter Topology Set Real

/-- At a faithful reference point, nonnegative relative entropy gives
the first law for every differentiable two-sided variation. -/
theorem first_law {S K : ℝ → ℝ} {s k : ℝ} (dS : HasDerivAt S s 0) (dK : HasDerivAt K k 0)
    (relative : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ (K t - K 0) - (S t - S 0)) : s = k := by
  have m : IsLocalMin (fun t => K t - S t) 0 := by
    filter_upwards [relative] with t ht
    linarith
  exact (sub_eq_zero.mp (m.hasDerivAt_eq_zero (dK.sub dS))).symm

section Rotating
open BTZ
variable {L G p q : ℝ}

theorem regular_temperature (hL : 0 < L) (hp : 0 < p) (hq : |q| < p)
    {T : ℝ} (regular : surfaceGravity L p q = 2 * π * T) :
    0 < T ∧ T = (p^2 - q^2) / (2 * π * L^2 * p) := by
  have eq : T = temperature L p q := by
    rw [temperature,regular,mul_div_cancel_left₀ _ (by positivity : 2 * π ≠ 0)]
  rw [eq]
  refine ⟨lt_of_le_of_ne (temperature_nonneg hL hp hq.le)
    (fun e => hq.ne ((extremal hL hp q).mp e.symm).symm),?_⟩
  rw [temperature,surfaceGravity]
  ring

/-- Vary both radii together. The first law fixes the previously
unknown entropy along that path. Only continuity at zero is needed
at the limiting zero-radius geometry. -/
theorem rotating_entropy (hL : 0 < L) (hg : 0 < G) (hp : 0 < p) (hq : |q| < p)
    (S : ℝ → ℝ) (start : S 0 = 0) (cont : ContinuousOn S (Icc 0 1))
    (smooth : ∀ t ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ S t)
    (law : ∀ t ∈ Ioo (0:ℝ) 1,
      deriv (fun x => mass L G (x*p) (x*q)) t =
        temperature L (t*p) (t*q) * deriv S t +
        angularVelocity L (t*p) (t*q) * deriv (fun x => spin L G (x*p) (x*q)) t) :
    S 1 = entropy G p := by
  let f := fun x => S x - entropy G (x*p)
  have reg : Differentiable ℝ (fun x => entropy G (x*p)) := by unfold entropy; fun_prop
  have zero (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt f 0 t := by
    have pos := mul_pos ht.1 hp
    have neq : temperature L (t*p) (t*q) ≠ 0 := by
      rw [Ne,extremal hL pos,abs_mul,abs_of_pos ht.1]
      exact (mul_lt_mul_of_pos_left hq ht.1).ne'
    have h := BTZ.first_law hL hg (fun x => x*p) (fun x => x*q) t _ _
      ((hasDerivAt_id' t).mul_const p) ((hasDerivAt_id' t).mul_const q) pos
    have same := mul_left_cancel₀ neq (add_right_cancel ((law t ht).symm.trans h))
    have der := (smooth t ht).hasDerivAt.sub (reg t).hasDerivAt
    rwa [same,sub_self] at der
  obtain ⟨_,_,eq⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) zero_lt_one
    (cont.sub reg.continuous.continuousOn) zero
  simpa [f,start,entropy,sub_eq_zero] using eq.symm

end Rotating

/-- The zero of the angular defect absorbs the variation of the length.
Only continuity at replica number one is needed. -/
theorem defect_derivative {curve : ℝ → ℝ} (h : ContinuousAt curve 1) (d : ℝ) :
    HasDerivAt (fun n => (n-1) * curve n / d) (curve 1 / d) 1 := by
  have slope : HasDerivAt (fun n => (n-1) * curve n) (curve 1) 1 := by
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    have shift : Tendsto (fun t : ℝ => 1+t) (𝓝[≠] 0) (𝓝 1) := by
      have cont : Continuous (fun t : ℝ => 1+t) := by fun_prop
      simpa using (cont.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    refine (h.tendsto.comp shift).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ne : t ≠ 0 := ht
    simp [Function.comp_def, smul_eq_mul, ne]
  exact slope.div_const d

/-- Differentiability of the total action implies differentiability
of the bulk remainder under the same continuity hypothesis. -/
theorem bulk_derivative {A bulk curve : ℝ → ℝ} {S d : ℝ}
    (entropy : HasDerivAt A S 1) (hc : ContinuousAt curve 1)
    (defect : A =ᶠ[𝓝 1] fun n => bulk n + (n-1) * curve n / d) :
    HasDerivAt bulk (S - curve 1 / d) 1 := by
  apply (entropy.sub (defect_derivative hc d)).congr_of_eventuallyEq
  filter_upwards [defect] with n hn
  simp [hn]

/-- The homologous minimum at the original geometry determines the
entropy of the normalized replica action. -/
theorem replica {S G ℏ length : ℝ} {A bulk curve : ℝ → ℝ}
    (entropy : HasDerivAt A S 1) (stationary : HasDerivAt bulk 0 1)
    (smooth : ContinuousAt curve 1) (minimum : curve 1 = length)
    (defect : A =ᶠ[𝓝 1] fun n => bulk n + (n-1) * curve n / (4*G*ℏ)) :
    S = length / (4*G*ℏ) := by
  have rhs := stationary.add (defect_derivative smooth (4*G*ℏ))
  have eq := entropy.unique (rhs.congr_of_eventuallyEq defect)
  simpa [minimum] using eq

theorem interval {S G L ℓ ε : ℝ} {A bulk curve : ℝ → ℝ}
    (entropy : HasDerivAt A S 1) (stationary : HasDerivAt bulk 0 1)
    (smooth : ContinuousAt curve 1) (minimum : curve 1 = Holography.surfaceLength L ℓ ε)
    (defect : A =ᶠ[𝓝 1] fun n => bulk n + (n-1) * curve n / (4*G)) :
    PhysicalInputs.IntervalRule S L G ℓ ε := by
  have h := replica (G := G) (ℏ := 1) entropy stationary smooth minimum (by simpa using defect)
  simpa [PhysicalInputs.IntervalRule] using h

end
end Theory.EntropyVariations
