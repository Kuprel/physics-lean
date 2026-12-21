import math.DampedSingular

/-!
# The exact null sets of the reduced energy measure

Above the first mass, both positive original mass and positive
length are detected. A possible zero-mass atom is removed by the
power of time.
-/
namespace Theory.DampedRadial
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real WilsonHankel LaplaceTests

open RadialShell WilsonInvariant RadialEnergy
variable {A : Data} {μ ν : Measure ℝ} {F : ℝ → ℝ} {m t : ℝ} {B : Set ℝ}

theorem amplitude_null (h : μ (Iio 0) = 0) :
    weighted μ amplitude B = 0 ↔ μ (B ∩ Ioi 0) = 0 := by
  rw [weighted,withDensity_apply_eq_zero amplitude_measurable.ennreal_ofReal]
  constructor
  · intro j
    refine measure_mono_null ?_ j
    intro x v
    exact ⟨(ENNReal.ofReal_pos.mpr (amplitude_pos v.2)).ne',v.1⟩
  intro j
  refine measure_mono_null (t:=Iio 0 ∪ (B ∩ Ioi 0)) ?_ (measure_union_null h j)
  intro x u
  rcases lt_trichotomy x 0 with p|p|p
  · exact Or.inl p
  · exact (u.1 (by simp [p,amplitude])).elim
  exact Or.inr ⟨u.2,p⟩

theorem ignore_lower (s : MeasurableSet B) (h : μ (Iio m) = 0) :
    μ (B ∩ Ici m) = μ B := by
  rw [← Measure.restrict_apply s,Measure.restrict_eq_self_of_ae_mem
    (show ∀ᵐ x ∂μ, x ∈ Ici m from MassLaplace.supported.mp h)]

theorem null_iff (d : Sixth A) (a : MassUV.Law (scalar A) μ)
    (r : Represents (reduced A) ν) (s : MeasurableSet B) :
    ν B = 0 ↔ volume (B ∩ Ioi A.rate) = 0 ∧ μ (B ∩ Ioi 0) = 0 := by
  have j (z : volume (B ∩ Ioi A.rate) = 0) : ν B = weighted μ amplitude B := by
    have v : volume (B ∩ Ici A.rate) = 0 := by
      refine measure_mono_null (t:=(B ∩ Ioi A.rate) ∪ {A.rate}) ?_
        (measure_union_null z (measure_singleton _))
      intro x h
      rcases (mem_Ici.mp h.2).eq_or_lt with p|p
      · exact Or.inr p.symm
      exact Or.inl ⟨h.1,p⟩
    rw [← ignore_lower s (support d a r),singular d a r (s.inter measurableSet_Ici) v,
      ignore_lower s (show weighted μ amplitude (Iio A.rate) = 0 from
        withDensity_absolutelyContinuous _ _ (d.support a))]
  constructor
  · intro h
    have w := controls_length d a r h
    rw [Measure.restrict_apply s] at w
    rw [j w,amplitude_null a.support] at h
    exact ⟨w,h⟩
  rintro ⟨v,h⟩
  rwa [j v,amplitude_null a.support]

end
end Theory.DampedRadial
