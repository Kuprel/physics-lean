import FromAxioms.UpperNullEntropy

/-!
# Extracting the diagonal of a transverse second variation

A finite measure on pairs need not have a kernel. Restrict it to thinner
and thinner deleted neighborhoods of the diagonal and project on the
first coordinate. By differentiation the infimum of their densities is
zero almost everywhere. Thus squares of small patches detect exactly
the absolutely continuous density of the diagonal measure.
-/
namespace FromAxioms.CutEntropy
noncomputable section
open MeasureTheory Filter Set Topology Metric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [SecondCountableTopology X]
    [BorelSpace X] {m : Measure X} [IsLocallyFiniteMeasure m] (v : VitaliFamily m)
    (ν : Measure (X × X)) [IsFiniteMeasure ν]

def diagonalPart := (ν.restrict (diagonal X)).map Prod.fst

def diagonalDensity (m : Measure X) (ν : Measure (X × X)) (x : X) :=
  ((diagonalPart ν).rnDeriv m x).toReal

theorem off_square :
    ∀ᵐ x ∂m, Tendsto (fun B => ν ((B ×ˢ B) \ diagonal X) / m B) (v.filterAt x) (𝓝 0) := by
  obtain ⟨d,anti,pos,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let band := fun n => {p : X × X | 0 < dist p.1 p.2 ∧ dist p.1 p.2 ≤ d n}
  have meas (n) : MeasurableSet (band n) :=
    (measurableSet_lt measurable_const (measurable_fst.dist measurable_snd)).inter
      (measurableSet_le (measurable_fst.dist measurable_snd) measurable_const)
  have dec : Antitone band := fun _ _ h _ hp => ⟨hp.1,hp.2.trans (anti.antitone h)⟩
  have empty : (⋂ n, band n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    have h := mem_iInter.mp hp
    exact (h 0).1.not_ge (ge_of_tendsto lim (.of_forall fun n => (h n).2))
  have small := tendsto_measure_iInter_atTop (μ:=ν)
    (fun n => (meas n).nullMeasurableSet) dec ⟨0,measure_ne_top _ _⟩
  rw [empty,measure_empty] at small
  let μ := fun n => (ν.restrict (band n)).map Prod.fst
  have inf : ∀ᵐ x ∂m, (⨅ n, (μ n).rnDeriv m x) = 0 := by
    apply (lintegral_eq_zero_iff (Measurable.iInf fun n => (μ n).measurable_rnDeriv m)).mp
    apply le_bot_iff.mp
    apply ge_of_tendsto small
    refine .of_forall fun n => ?_
    have h : μ n univ = ν (band n) := by
      simp [μ,Measure.map_apply measurable_fst]
    exact le_trans (lintegral_mono fun x => iInf_le (fun k => (μ k).rnDeriv m x) n)
      (Measure.lintegral_rnDeriv_le.trans h.le)
  have diff : ∀ᵐ x ∂m, ∀ n, Tendsto (fun B => μ n B / m B)
      (v.filterAt x) (𝓝 ((μ n).rnDeriv m x)) :=
    ae_all_iff.mpr fun n => v.ae_tendsto_rnDeriv (μ n)
  filter_upwards [inf,diff] with x hi hd
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε he
  obtain ⟨n,hn⟩ := iInf_lt_iff.mp (hi.trans_lt he)
  filter_upwards [(hd n).eventually (gt_mem_nhds hn),v.eventually_filterAt_measurableSet x,
    v.eventually_filterAt_subset_closedBall x (half_pos (pos n))] with B hB bm b
  apply le_trans _ hB.le
  apply ENNReal.div_le_div_right
  dsimp only [μ]
  rw [Measure.map_apply measurable_fst bm,
    Measure.restrict_apply (measurable_fst bm)]
  apply measure_mono
  rintro ⟨y,z⟩ ⟨⟨hy,hz⟩,hne⟩
  refine ⟨hy,dist_pos.mpr hne,?_⟩
  change dist y z ≤ d n
  have a := mem_closedBall.mp (b hy)
  have c := mem_closedBall.mp (b hz)
  linarith [dist_triangle_right y z x]

theorem square_density :
    ∀ᵐ x ∂m, Tendsto (fun B => ν.real (B ×ˢ B) / m.real B)
      (v.filterAt x) (𝓝 (diagonalDensity m ν x)) := by
  let : IsFiniteMeasure (diagonalPart ν) := by unfold diagonalPart; infer_instance
  filter_upwards [off_square v ν,v.ae_tendsto_rnDeriv (diagonalPart ν),
    (diagonalPart ν).rnDeriv_lt_top m] with x h k l
  have s := k.add h
  rw [add_zero] at s
  have t := (ENNReal.tendsto_toReal l.ne).comp s
  refine t.congr' ?_
  filter_upwards [v.eventually_filterAt_measurableSet x] with B hb
  have e : Prod.fst ⁻¹' B ∩ diagonal X = (B ×ˢ B) ∩ diagonal X := by
    ext ⟨y,z⟩
    change y ∈ B ∧ y = z ↔ (y ∈ B ∧ z ∈ B) ∧ y = z
    exact ⟨fun ⟨a,p⟩ => ⟨⟨a,p ▸ a⟩,p⟩,fun ⟨a,p⟩ => ⟨a.1,p⟩⟩
  rw [Function.comp_apply,diagonalPart,Measure.map_apply measurable_fst hb,
    Measure.restrict_apply (measurable_fst hb),e,← ENNReal.add_div,
    measure_inter_add_sdiff _ measurableSet_diagonal,ENNReal.toReal_div]
  rfl

end
end FromAxioms.CutEntropy
