import FromAxioms.SpinIrrep

/-!
# Nonzero packets on both momentum shells

In spatial coordinates the omitted origin is a null set. Both
invariant measures give positive finite measure to some Borel set.
Its indicator provides a common support for any finite spin basis.
-/

namespace FromAxioms.ShellPackets
open MeasureTheory Wigner ShellMeasure BorelFrames Filter
open scoped ENNReal
noncomputable section

variable {m : ℝ} {μ : Measure (Shell m)}

def Region (μ : Measure (Shell m)) : Prop :=
  ∃ s, MeasurableSet s ∧ 0 < μ s ∧ μ s < ∞

theorem spatial_measurable : Measurable (fun p : Shell m => spatial p.momentum) := by
  refine Measurable.comp (g := spatial) ?_ continuous_momentum.measurable
  apply measurable_pi_lambda
  intro i
  fin_cases i
  · exact measurable_pi_apply 1
  · exact measurable_pi_apply 2
  · exact measurable_pi_apply 3

theorem region {s : Set Spatial} (P : Spatial → Shell m) (hp : Measurable P)
    (hs : ∀ᵐ v ∂volume, v ∈ s)
    (e : ∀ v ∈ s, spatial (P v).momentum = v)
    (pos : ∀ v ∈ s, 0 < energyOf m v) : Region (measure s P) := by
  let ν := (volume : Measure Spatial).withDensity (density m)
  have hf : SigmaFinite ν := SigmaFinite.withDensity_of_ne_top'
    (fun _ => ENNReal.ofReal_ne_top)
  have nz : ν ≠ 0 := by
    intro h
    have z := (withDensity_eq_zero_iff (density_measurable m).aemeasurable).mp h
    obtain ⟨v,hv,ev⟩ := (hs.and z).exists
    exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pos v hv))).ne' ev
  have id : (measure s P).map (fun p => spatial p.momentum) = ν := by
    rw [ShellMeasure.measure,Measure.restrict_eq_self_of_ae_mem hs,Measure.map_map spatial_measurable hp]
    refine (Measure.map_congr ?_).trans (Measure.map_id)
    exact (withDensity_absolutelyContinuous volume (density m)).ae_le
      (hs.mono fun v hv => e v hv)
  obtain ⟨n,hn⟩ := (Measure.exists_measure_inter_spanningSets_pos (μ := ν) Set.univ).mpr
    (pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr nz))
  rw [Set.univ_inter] at hn
  have me := measurableSet_spanningSets ν n
  have eq := Measure.map_apply (μ := measure s P) spatial_measurable me
  rw [id] at eq
  exact ⟨_,spatial_measurable me,eq ▸ hn,eq ▸ measure_spanningSets_lt_top ν n⟩

theorem rest_region (hm : 0 < m) : Region (massive hm) :=
  region _ (shell_cont hm).measurable (ae_of_all _ fun _ => Set.mem_univ _)
    (fun v _ => spatial_shellPoint hm v) (fun v _ => energyOf_pos hm v)

theorem light_region : Region light :=
  region _ light_measurable (by
    filter_upwards [Measure.ae_ne (volume : Measure Spatial) 0] with v hv
    exact (LightMeasure.domain_iff v).mpr hv)
    (fun _ h => LightMeasure.spatial_point h) (fun _ h => h)

theorem inside {s : Set (Shell m)} (hs : 0 < μ s) {P : Shell m → Prop}
    (h : ∀ᵐ p ∂μ, P p) : ∃ p ∈ s, P p :=
  Measure.exists_mem_of_measure_ne_zero_of_ae hs.ne' (ae_restrict_of_ae h)

theorem packet {V : Type*} [NormedAddCommGroup V] (r : Region μ) (v : V) (hv : v ≠ 0) :
    ∃ f : Lp V 2 μ, f ≠ 0 := by
  obtain ⟨s,hs,hp,hf⟩ := r
  refine ⟨indicatorConstLp 2 hs hf.ne v,fun h => hv ?_⟩
  have eq : ∀ᵐ p ∂μ, p ∈ s → (indicatorConstLp 2 hs hf.ne v) p = v :=
    indicatorConstLp_coeFn_mem
  rw [h] at eq
  obtain ⟨p,hs,hv,h0⟩ := inside hp (eq.and (Lp.coeFn_zero V 2 μ))
  exact (hv hs).symm.trans h0

theorem rest_packet (hm : 0 < m) (n : ℕ) :
    ∃ f : ParticleHilbert.MassiveSpace hm n, f ≠ 0 := by
  apply packet (rest_region hm) (SpinPower.coefficients n 1)
  intro he
  have h := (SpinPower.coefficients n).injective (he.trans (map_zero _).symm)
  exact one_ne_zero (congrFun h 0 : (1 : ℂ) = 0)

theorem light_packet : ∃ f : ParticleHilbert.LightSpace, f ≠ 0 :=
  packet light_region 1 one_ne_zero

end
end FromAxioms.ShellPackets
