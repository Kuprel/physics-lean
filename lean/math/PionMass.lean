import math.PionWard

/-!
# Gell-Mann–Oakes–Renner in the two-mass chiral limit

The spectral hypothesis is on the non-pion sector. The remainder need
not be uniformly bounded, and its continuum may reach zero in the limit.
-/
namespace Theory.Pion
noncomputable section
open MeasureTheory Filter Set Topology Asymptotics

def cone : Set Masses := {p | 0 < p.1 ∧ 0 < p.2}
abbrev chiral := 𝓝[cone] ((0,0) : Masses)

theorem positive : ∀ᶠ p in chiral, 0 < total p := by
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact add_pos hp.1 hp.2

theorem vanishing : Tendsto total chiral (𝓝 0) := by
  have h : Continuous total := by unfold total; fun_prop
  simpa [total] using (h.tendsto (0,0)).mono_left
    (nhdsWithin_le_nhds (s := cone))

variable {D : Masses → Data} {sigma : ℝ}

structure ChiralData (D : Masses → Data) (sigma : ℝ) : Prop where
  ward : ∀ᶠ p in chiral, (D p).Ward p
  up : Tendsto (fun p => (D p).up) chiral (𝓝 (-sigma))
  down : Tendsto (fun p => (D p).down) chiral (𝓝 (-sigma))

theorem ratio (h : ChiralData D sigma)
    (hr : Tendsto (fun p => total p * (D p).rest) chiral (𝓝 0)) :
    Tendsto (fun p => (D p).decay^2 * (D p).massSq / total p) chiral (𝓝 sigma) := by
  have a := (((h.up.add h.down).div_const 2).neg).sub hr
  rw [show -((-sigma + -sigma)/2) - 0 = sigma by ring] at a
  refine a.congr' ?_
  filter_upwards [h.ward,positive] with p hp ht
  rw [Data.exact_identity hp,mul_div_cancel_left₀ _ ht.ne']

/-- A subtracted susceptibility. The measure can include atoms and a
continuous spectrum. E is a squared invariant mass. The bound on the
spectral weight can include ultraviolet subtraction factors. -/
structure Background {ι : Type*} [MeasurableSpace ι] (μ : Measure ι) (D : Masses → Data) where
  E : Masses → ι → ℝ
  weight : Masses → ι → ℝ
  subtraction : Masses → ℝ
  subtractionLimit : ∃ a, Tendsto subtraction chiral (𝓝 a)
  representation : ∀ᶠ p in chiral, (D p).rest = subtraction p +
    ∫ i, weight p i / E p i ∂μ
  measurable : ∀ᶠ p in chiral, AEStronglyMeasurable (fun i => weight p i / E p i) μ
  majorant : ι → ℝ
  finite : Integrable majorant μ
  scale : ℝ
  scale_pos : 0 < scale
  bounds : ∀ᶠ p in chiral, ∀ i, ‖weight p i‖ ≤ majorant i ∧ scale * total p ≤ E p i
  spectrum : ∀ᵐ i ∂μ, ∃ s > 0, Tendsto (fun p => E p i) chiral (𝓝 s)

variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}

theorem suppressed (b : Background μ D) :
    Tendsto (fun p => total p * (D p).rest) chiral (𝓝 0) := by
  have h : Tendsto (fun p => ∫ i, total p * (b.weight p i / b.E p i) ∂μ)
      chiral (𝓝 (∫ _i, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun i => b.majorant i / b.scale) ?_ ?_ (b.finite.div_const b.scale) ?_
    · filter_upwards [b.measurable] with p hp
      exact hp.const_mul _
    · filter_upwards [positive,b.bounds] with p hp hb
      filter_upwards with i
      have hi := hb i
      have he := lt_of_lt_of_le (mul_pos b.scale_pos hp) hi.2
      rw [norm_mul,norm_div,Real.norm_of_nonneg hp.le,Real.norm_of_nonneg he.le,
        ← mul_div_assoc,div_le_div_iff₀ he b.scale_pos]
      calc
        _ ≤ total p * b.majorant i * b.scale :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi.1 hp.le) b.scale_pos.le
        _ = b.majorant i * (b.scale * total p) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hi.2 ((norm_nonneg _).trans hi.1)
    · filter_upwards [b.spectrum] with i hi
      obtain ⟨s,hs,hlim⟩ := hi
      have h0 := (vanishing.div hlim hs.ne').mul_const (b.majorant i)
      rw [zero_div,zero_mul] at h0
      apply squeeze_zero_norm' _ h0
      have hi' : ∀ᶠ p in chiral, ‖b.weight p i‖ ≤ b.majorant i := by
        exact b.bounds.mono fun _ hp => (hp i).1
      filter_upwards [hi',positive,hlim.eventually (lt_mem_nhds hs)] with p hp ha he
      rw [norm_mul,norm_div,Real.norm_of_nonneg ha.le,Real.norm_of_nonneg (le_of_lt he),
        Pi.div_apply, div_mul_eq_mul_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp ha.le) (le_of_lt he)
  rw [integral_zero] at h
  obtain ⟨a,ha⟩ := b.subtractionLimit
  have l := (vanishing.mul ha).add h
  rw [zero_mul,zero_add] at l
  refine l.congr' ?_
  filter_upwards [b.representation] with p hp
  rw [hp,mul_add,integral_const_mul]

theorem gmor (h : ChiralData D sigma) (b : Background μ D) :
    (fun p => (D p).decay^2 * (D p).massSq - total p * sigma) =o[chiral] total := by
  rw [isLittleO_iff_tendsto' (positive.mono fun _ hp e => (hp.ne' e).elim)]
  have t := (ratio h (suppressed b)).sub_const sigma
  rw [sub_self] at t
  refine t.congr' ?_
  filter_upwards [positive] with p hp
  rw [sub_div,mul_div_cancel_left₀ _ hp.ne']

end
end Theory.Pion
