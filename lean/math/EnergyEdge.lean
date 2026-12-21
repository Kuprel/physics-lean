import math.EnergyRatio
import math.MassContinuous

/-!
# The exact mass threshold and the leading energy coefficient

Positive energy rate gives an exponential bound on the twice
integrated profile. Conversely, the residue formula at any lower
bound on mass gives a bound on the original energy.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real WilsonInvariant
variable {A : Data} {t s a u : ℝ}
variable {μ : Measure ℝ} {m : ℝ}

theorem Sixth.ceiling (d : Sixth A) (p : 0 < A.rate) :
    ∃ C, ∀ᶠ t in atTop, scalar A t ≤ exp (-A.rate*t) * C := by
  let c := 15*A.rate^2/2
  have u : 0 < c := by unfold c; positivity
  have h : c < 15*A.rate^2 := by unfold c at *; linarith
  refine ⟨exp A.rate * A.Y 1 / c,?_⟩
  filter_upwards [eventually_ge_atTop 1,d.ratio.eventually (lt_mem_nhds h)] with t b y
  have v := zero_lt_one.trans_le b
  have j := (lt_div_iff₀ (d.scalar_pos v)).mp y
  have g := A.upper zero_lt_one b p le_rfl
  simp only [Data.comparison,one_pow,one_mul,mul_one] at g
  rw [neg_mul,exp_neg,← div_eq_inv_mul,le_div_iff₀ (exp_pos _),le_div_iff₀ u]
  calc
    _ = exp (A.rate*t)*(c*scalar A t) := by ring
    _ ≤ exp (A.rate*t)*(t^2*A.Y t) := mul_le_mul_of_nonneg_left j.le (exp_pos _).le
    _ ≤ t^3*exp (A.rate*t)*A.Y t := by
      rw [show exp (A.rate*t)*(t^2*A.Y t) = t^2*exp (A.rate*t)*A.Y t by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ b (by decide)) (exp_pos _).le) (A.pos t v).le
    _ ≤ _ := g

theorem Sixth.support (d : Sixth A) (a : MassUV.Law (scalar A) μ) :
    μ (Iio A.rate) = 0 := by
  rcases A.rate_nonneg.eq_or_lt with e|p
  · rw [← e]; exact a.support
  obtain ⟨C,h⟩ := d.ceiling p
  exact (RadialTrace.samples a).edge (C:=C) (MassUV.late_sample.eventually h).frequently

def envelope (A : Data) (m t : ℝ) := exp (m*t) * (t^3*√t) * A.Y t

theorem Sixth.residue (d : Sixth A) (a : MassUV.Law (scalar A) μ) (b : μ (Iio m) = 0) :
    Tendsto (envelope A m) atTop (𝓝 (15*A.rate^2 * (μ.real {m} * MassProfile.profile m 0))) := by
  apply (d.ratio.mul (a.residue b)).congr'
  filter_upwards [eventually_gt_atTop 0] with t p
  have h := d.scalar_pos p
  rw [MassUV.scaledAt,envelope]
  field_simp

theorem Sixth.lower_bound (d : Sixth A) (a : MassUV.Law (scalar A) μ) (b : μ (Iio m) = 0) :
    m ≤ A.rate := by
  by_contra! h
  let c := 15*A.rate^2 * (μ.real {m} * MassProfile.profile m 0) + 1
  have w : 15*A.rate^2 * (μ.real {m} * MassProfile.profile m 0) < c := lt_add_one _
  obtain ⟨t,⟨k,j⟩,p⟩ := ((((d.residue a b).eventually (gt_mem_nhds w)).and
    (A.lower_exponential h c)).and (eventually_ge_atTop 1)).exists
  have q := zero_lt_one.trans_le p
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)] at j
  apply (not_lt_of_ge (le_of_lt k))
  rw [envelope,mul_right_comm,mul_comm (exp _)]
  exact lt_of_lt_of_le j (le_mul_of_one_le_right (mul_nonneg (A.pos t q).le (exp_pos _).le)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ p) (Real.one_le_sqrt.mpr p)))

theorem Sixth.edge (d : Sixth A) (a : MassUV.Law (scalar A) μ) :
    μ (Iio m) = 0 ↔ m ≤ A.rate :=
  ⟨d.lower_bound a,fun l => measure_mono_null (Iio_subset_Iio l) (d.support a)⟩

theorem Sixth.least (d : Sixth A) (a : MassUV.Law (scalar A) μ) :
    IsLeast μ.support A.rate := by
  have b : Ici A.rate ∈ ae μ := MassLaplace.supported.mp (d.support a)
  refine ⟨?_,fun _ y => Measure.support_subset_of_isClosed isClosed_Ici b y⟩
  rw [Measure.mem_support_iff_forall]
  intro U h
  obtain ⟨r,s,⟨p,q⟩,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  by_contra! z
  apply q.not_ge
  refine (d.edge a).mp (MassLaplace.supported.mpr ?_)
  filter_upwards [b,compl_mem_ae_iff.mpr (nonpos_iff_eq_zero.mp z)] with x c y
  exact le_of_not_gt fun w => y (k ⟨p.trans_le c,w⟩)

end
end Theory.RadialEnergy
