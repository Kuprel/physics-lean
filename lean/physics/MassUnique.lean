import physics.MassIntervals
import physics.MassTail

/-!
# Uniqueness of the full invariant-mass law from late scalar readings

For any fixed lattice spacing, equality at all sufficiently late
integer multiples forces equality of the measures, including all
atoms. This identification uses exact readings, not asymptotic fits.
-/
namespace Theory.MassUV
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology

variable {μ ν : Measure ℝ} {F G : ℝ → ℝ} {t : ℝ}

theorem Law.right (r : Law F μ) (x : ℝ) :
    Tendsto (fun y => μ (Iic y)) (𝓝[>] x) (𝓝 (μ (Iic x))) := by
  have e : (⋂ y > x, Iic y) = Iic x := by
    ext z
    simp only [mem_iInter,mem_Iic]
    exact ⟨fun h => le_of_not_gt (fun k => by
      obtain ⟨y,u,v⟩ := exists_between k
      exact v.not_ge (h y u)),fun h _ a => h.trans a.le⟩
  exact e ▸ tendsto_measure_biInter_gt (μ := μ) (s := Iic) (a := x)
    (fun _ _ => nullMeasurableSet_Iic) (fun _ _ _ h => Iic_subset_Iic.mpr h)
    ⟨x+1,lt_add_one _,r.local_finite _⟩

theorem compare (r : Law F μ) (s : Law G ν) (p : 0 < t)
    (h : ∀ c : ℝ, 0 < c → quadraticMoment μ t c = quadraticMoment ν t c)
    {x y : ℝ} (v : 0 < x) (b : x < y) : μ (Iic x) ≤ ν (Iic y) := by
  let u := ((t*y)^2 - (t*x)^2)/2
  have j : 0 < u := by
    have e : 0 < y := v.trans b
    apply half_pos
    apply sub_pos.mpr
    gcongr
  have k : (t*x)^2+2*u = (t*y)^2 := by unfold u; ring
  have w := (r.interval p v b j k).1
  have q := (s.interval p v b j k).2
  have eq : change μ t ((t*x)^2) u = change ν t ((t*x)^2) u := by
    rw [change,change,h _ (by positivity),h _ (by positivity),h _ (by positivity)]
  rw [eq] at w
  apply (ENNReal.toReal_le_toReal (r.local_finite _) (s.local_finite _)).mp
  exact le_of_mul_le_mul_left (w.trans q) (by positivity : 0 < 2*u^2)

theorem compare_closed (r : Law F μ) (s : Law G ν) (p : 0 < t)
    (h : ∀ c : ℝ, 0 < c → quadraticMoment μ t c = quadraticMoment ν t c)
    (x : ℝ) : μ (Iic x) ≤ ν (Iic x) := by
  rcases lt_or_ge x 0 with v|v
  · rw [measure_mono_null (Iic_subset_Iio.mpr v) r.support]
    exact bot_le
  apply ge_of_tendsto (s.right x)
  filter_upwards [self_mem_nhdsWithin] with y b
  obtain ⟨z,f,g⟩ := exists_between (show x < y from b)
  exact (measure_mono (Iic_subset_Iic.mpr f.le)).trans (compare r s p h (v.trans_lt f) g)

theorem unique (r : Law F μ) (s : Law G ν) (p : 0 < t)
    (h : ∀ᶠ n : ℕ in atTop, F ((n+1:ℝ)*t) = G ((n+1:ℝ)*t)) : μ = ν := by
  have e (c : ℝ) (b : 0 < c) := common_moments r s p h b
  have k (x : ℝ) : μ (Iic x) = ν (Iic x) :=
    le_antisymm (compare_closed r s p e x) (compare_closed s r p (fun c b => (e c b).symm) x)
  apply Measure.ext_of_Ioc' μ ν
  · exact fun _ _ _ => ne_top_of_le_ne_top (r.local_finite _) (measure_mono Ioc_subset_Iic_self)
  intro x y a
  rw [← Iic_sdiff_Iic,measure_sdiff (Iic_subset_Iic.mpr a.le) nullMeasurableSet_Iic (r.local_finite _),
    measure_sdiff (Iic_subset_Iic.mpr a.le) nullMeasurableSet_Iic (s.local_finite _),k x,k y]

theorem same_data (r : Law F μ) (s : Law G ν) (p : 0 < t) :
    (∀ᶠ n : ℕ in atTop, F ((n+1:ℝ)*t) = G ((n+1:ℝ)*t)) ↔ ∀ y, 0 < y → F y = G y := by
  constructor
  · intro h y a
    rw [r.value y a,s.value y a,unique r s p h]
  exact fun h => Eventually.of_forall fun _ => h _ (by positivity)

end
end Theory.MassUV
