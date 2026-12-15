import FromAxioms.Imprimitivity

/-!
# Densities of the momentum probabilities of arbitrary particles

Use the invariant measure on four-momentum space concentrated on the
orbit. Its spatial projection has density 1/E. The origin has zero
volume, so this description works on the light cone too.
-/

namespace FromAxioms.ShellDensity
open MeasureTheory Filter Wigner SpinFrame SpinPoincare BorelFrames
open SharpMass ShellMeasure ShellPackets MomentumProjection
open scoped ENNReal
noncomputable section

variable {m : ℝ} {μ : Measure (Shell m)}

def base (μ : Measure (Shell m)) := μ.map Shell.momentum

theorem measurable_spatial : Measurable spatial := by
  apply measurable_pi_lambda
  intro i
  fin_cases i
  · exact measurable_pi_apply 1
  · exact measurable_pi_apply 2
  · exact measurable_pi_apply 3

theorem spatial_map {s : Set Spatial} (F : Spatial → Shell m) (hf : Measurable F)
    (hs : ∀ᵐ v ∂volume, v ∈ s)
    (e : ∀ v ∈ s, spatial (F v).momentum = v) :
    (base (measure s F)).map spatial = (volume : Measure Spatial).withDensity (density m) := by
  have meas := measurable_spatial
  rw [base,Measure.map_map meas continuous_momentum.measurable,ShellMeasure.measure,
    Measure.restrict_eq_self_of_ae_mem hs, Measure.map_map (meas.comp continuous_momentum.measurable) hf]
  refine (Measure.map_congr ?_).trans Measure.map_id
  exact (withDensity_absolutelyContinuous volume (density m)).ae_le
    (hs.mono fun v hv => e v hv)

theorem sigma {s : Set Spatial} (F : Spatial → Shell m) (hf : Measurable F)
    (hs : ∀ᵐ v ∂volume, v ∈ s)
    (e : ∀ v ∈ s, spatial (F v).momentum = v) : SigmaFinite (base (measure s F)) := by
  have meas := measurable_spatial
  apply SigmaFinite.of_map _ meas.aemeasurable
  rw [spatial_map F hf hs e]
  exact SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)

theorem invariant (inv : ∀ A : Spinor, MeasurePreserving (fun p => A • p) μ μ)
    (A : Spinor) : MeasurePreserving (move A) (base μ) (base μ) := by
  refine ⟨(move A).continuous.measurable,?_⟩
  rw [base,Measure.map_map (move A).continuous.measurable continuous_momentum.measurable]
  exact (Measure.map_map continuous_momentum.measurable (inv A).measurable).symm.trans
    (congrArg (fun ρ : Measure (Shell m) => ρ.map Shell.momentum) (inv A).map_eq)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : SharpMass.Action H} (h : Eligible U)

structure Orbit (h : Eligible U) where
  mass : ℝ
  nonneg : 0 ≤ mass
  measure : Measure (Shell mass)
  standard : (∃ hm : 0 < mass, measure = massive hm) ∨
    (∃ hm : mass = 0, hm ▸ measure = light)
  detected : ∀ s, MeasurableSet s →
    ((∀ x, (data h).μ x s = 0) ↔ base measure s = 0)
  sigmaFinite : SigmaFinite (base measure)
  inv : ∀ A : Spinor, MeasurePreserving (move A) (base measure) (base measure)

theorem orbit : Nonempty (Orbit h) := by
  obtain ⟨t,ht,ν,std,_,null⟩ := NullOrbit.measure_class h
  refine ⟨⟨t,ht,ν,std,fun s hs => ?_,?_,?_⟩⟩
  · rw [base,Measure.map_apply continuous_momentum.measurable hs]
    exact null s hs
  · rcases std with ⟨pos,rfl⟩|⟨rfl,rfl⟩
    · exact sigma _ (shell_cont pos).measurable (ae_of_all _ fun _ => Set.mem_univ _)
        (fun v _ => spatial_shellPoint pos v)
    · exact sigma _ light_measurable (by
        filter_upwards [Measure.ae_ne (volume : Measure Spatial) 0] with v hv
        exact (LightMeasure.domain_iff v).mpr hv)
        (fun _ he => LightMeasure.spatial_point he)
  · rcases std with ⟨pos,rfl⟩|⟨rfl,rfl⟩
    · exact invariant (massive_invariant pos)
    · exact invariant light_invariant

namespace Orbit
variable {h} (O : Orbit h)
abbrev ρ := base O.measure

instance : SigmaFinite O.ρ := O.sigmaFinite

omit [CompleteSpace H] in
theorem ac (x : H) : (data h).μ x ≪ O.ρ :=
  Measure.AbsolutelyContinuous.mk fun s hs z => (O.detected s hs).mpr z x

def density (x : H) := ((data h).μ x).rnDeriv O.ρ

omit [CompleteSpace H] in
theorem distribution (x : H) : O.ρ.withDensity (O.density x) = (data h).μ x :=
  Measure.withDensity_rnDeriv_eq _ _ (O.ac x)

def Bounded (x : H) : Prop :=
  ∃ n : ℕ, ∀ s : Set Four, MeasurableSet s → (data h).μ x s ≤ (n : ℝ≥0∞) * O.ρ s

omit [CompleteSpace H] in
theorem bounded_motion (g : Lifted) {x : H} (b : O.Bounded x) : O.Bounded (U g x) := by
  obtain ⟨n,hx⟩ := b
  refine ⟨n,fun s hs => ?_⟩
  rw [SharpMass.covariance,Measure.map_apply (move _).continuous.measurable hs]
  refine (hx _ ((move g.linear).continuous.measurable hs)).trans_eq ?_
  rw [(O.inv g.linear).measure_preimage hs.nullMeasurableSet]

def region (x : H) (n : ℕ) := {p | O.density x p < n}

omit [CompleteSpace H] in
theorem measurable (x : H) (n : ℕ) : MeasurableSet (O.region x n) :=
  measurableSet_lt (Measure.measurable_rnDeriv _ _) measurable_const

def truncate (x : H) (n : ℕ) := P (data h) (O.measurable x n) x

theorem truncated_bound (x : H) (n : ℕ) : O.Bounded (O.truncate x n) := by
  refine ⟨n,fun s hs => ?_⟩
  have u : (data h).μ (O.truncate x n) = ((data h).μ x).restrict (O.region x n) :=
    law (data h) (O.measurable x n) x
  rw [u,Measure.restrict_apply hs,← O.distribution x,withDensity_apply _ (hs.inter (O.measurable x n))]
  refine le_trans ?_ (mul_le_mul_right (measure_mono (Set.inter_subset_left (t := O.region x n))) _)
  rw [← setLIntegral_const]
  exact lintegral_mono_ae ((ae_restrict_mem (hs.inter (O.measurable x n))).mono
    fun p hp => le_of_lt hp.2)

theorem approximate (x : H) : Tendsto (O.truncate x) atTop (nhds x) := by
  have m : Monotone (O.region x) :=
    fun i j a p e => lt_of_lt_of_le (show O.density x p < i from e)
      (show (i : ℝ≥0∞) ≤ j from Nat.cast_le.mpr a)
  have e : (⋃ n, O.region x n) =ᵐ[(data h).μ x] Set.univ := by
    filter_upwards [(O.ac x).ae_le (Measure.rnDeriv_lt_top ((data h).μ x) O.ρ)] with p hp
    exact propext (iff_of_true (Set.mem_iUnion.mpr (ENNReal.exists_nat_gt hp.ne)) trivial)
  have t := tendsto_measure_iUnion_atTop (μ := (data h).μ x) m
  rw [measure_congr e] at t
  have v := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp t
  have a := (tendsto_const_nhds (x := ((data h).μ x Set.univ).toReal) |>.sub v).sqrt
  rw [sub_self, Real.sqrt_zero] at a
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine a.congr' (Eventually.of_forall fun n => ?_)
  change Real.sqrt (((data h).μ x).real Set.univ - ((data h).μ x).real (O.region x n))
    = dist (O.truncate x n) x
  rw [(data h).mass, ← sq_norm _ (O.measurable x n), ← pythagoras _ (O.measurable x n) x,
    add_sub_cancel_left, Real.sqrt_sq (norm_nonneg _),dist_eq_norm_sub']
  rfl

theorem dense : Dense {x | O.Bounded x} :=
  fun x => mem_closure_of_tendsto (O.approximate x) (Eventually.of_forall (O.truncated_bound x))

end Orbit

end
end FromAxioms.ShellDensity
