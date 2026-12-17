import FromAxioms.GraphSpectrum
import FromAxioms.NullAlgebraGraphs

/-!
# Endpoint control for the relative modular spectrum

Cyclicity controls the zero end of the bounded transform. The opposite
identity vector controls the other end, including the exponential moment.
Neither argument requires the varying vector to be separating.
-/
namespace FromAxioms.RelativeGraph
noncomputable section
open DoubleCommutant CutEntropy Set Submodule Filter Topology MeasureTheory
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a x u v : H} {M : Algebra H} {r : Param}

namespace ModularSpectrum

theorem one_mass (M : Algebra H) (a : H) (hx : ‖x‖ = 1) :
    (law M a x).real univ = 1 := by rw [mass,hx,one_pow]

theorem estimate (cyc : Cyclic M a) (ha : ‖a‖ = 1) (hx : ‖x‖ = 1) (r : Param) :
    ∫ z, kernel r (value z) ∂law M a x ≤ 1 / (1+(r:ℝ)) := by
  rw [resolvent]
  let G := system (fun _ => M) monotone_const a ha (fun _ => cyc)
    (continuous_const (X:=ℝ) (y:=x)) (fun _ => hx)
  exact sub_nonneg.mp (G.nonneg 0 0 r)

theorem residual_formula (M : Algebra H) (a : H) (hx : ‖x‖ = 1) (r : Param) :
    ∫ z, 1 - (r:ℝ) * kernel r (value z) ∂law M a x = residual M a x r := by
  rw [integral_sub (integrable_const _) ((integrable_kernel M a x r).const_mul _),
    integral_const,one_mass M a hx,one_smul,integral_const_mul,resolvent,res_identity hx,
    density,mul_sub,← add_sub_assoc,← mul_div_assoc (r:ℝ) 1,← add_div,mul_one,div_self]
  have hp : 0 < (r:ℝ) := r.property
  positivity

theorem no_atom {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} {b : ℝ} (h : μ.real {z | f z = b} ≤ 0) :
    ∀ᵐ z ∂μ, f z ≠ b := by
  rw [ae_iff]
  simp only [ne_eq,not_not]
  exact ((ENNReal.toReal_eq_zero_iff _).mp
    (le_antisymm h ENNReal.toReal_nonneg)).resolve_right (measure_ne_top _ _)

theorem positive (cyc : Cyclic M a) (hx : ‖x‖ = 1) :
    ∀ᵐ z ∂law M a x, 0 < value z := by
  let S := {z : Space M a x | value z = 0}
  have ms : MeasurableSet S := (isClosed_eq (cont_value M a x) continuous_const).measurableSet
  have h : (law M a x).real S ≤ 0 := by
    apply ge_of_tendsto (res_vanish cyc x)
    refine .of_forall fun n => ?_
    let r := level n
    rw [← residual_formula M a hx,← integral_indicator_one ms]
    refine integral_mono ((integrable_const _).indicator ms)
      ((integrable_const _).sub ((integrable_kernel M a x r).const_mul _)) (fun z => ?_)
    change S.indicator 1 z ≤ 1-(r:ℝ)*kernel r (value z)
    by_cases hz : z ∈ S
    · change value z = 0 at hz
      rw [indicator_of_mem (show z ∈ S from hz)]
      simp [hz,kernel]
    rw [indicator_of_notMem hz]
    exact sub_nonneg.mpr (kernel_bounds r (bounds z)).2
  filter_upwards [no_atom (f:=value (M:=M) (a:=a) (x:=x)) h] with z hz
  exact lt_of_le_of_ne (bounds z).1 (Ne.symm hz)

theorem below_one (cyc : Cyclic M a) (ha : ‖a‖ = 1) (hx : ‖x‖ = 1) :
    ∀ᵐ z ∂law M a x, value z < 1 := by
  let S := {z : Space M a x | value z = 1}
  have ms : MeasurableSet S := (isClosed_eq (cont_value M a x) continuous_const).measurableSet
  have h : (law M a x).real S ≤ 0 := by
    obtain ⟨δ,_,pos,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
    apply ge_of_tendsto lim
    refine .of_forall fun n => ?_
    let r : Param := ⟨δ n,pos n⟩
    have hr : 0 < (r:ℝ) := pos n
    calc
      _ = ∫ z, S.indicator 1 z ∂law M a x := (integral_indicator_one ms).symm
      _ ≤ ∫ z, (r:ℝ)*kernel r (value z) ∂law M a x := by
        refine integral_mono ((integrable_const _).indicator ms)
          ((integrable_kernel M a x r).const_mul _) (fun z => ?_)
        by_cases hz : z ∈ S
        · rw [indicator_of_mem hz,show value z = 1 from hz,kernel]
          simp [hr.ne']
        rw [indicator_of_notMem hz]
        exact mul_nonneg hr.le (kernel_bounds r (bounds z)).1
      _ ≤ (r:ℝ)*1 := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left ((estimate cyc ha hx r).trans
          (div_le_self zero_le_one (le_add_of_nonneg_right hr.le))) hr.le
      _ = δ n := mul_one _
  filter_upwards [no_atom (f:=value (M:=M) (a:=a) (x:=x)) h] with z hz
  exact lt_of_le_of_ne (bounds z).2 hz

theorem form_integrable (cyc : Cyclic M a) (ha : ‖a‖ = 1) (hx : ‖x‖ = 1) :
    Integrable (fun z => value z / (1-value z)) (law M a x) := by
  obtain ⟨δ,_,pos,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let r := fun n => (⟨δ n,pos n⟩ : Param)
  have t : ∀ᵐ z ∂law M a x, Tendsto (fun n => kernel (r n) (value z)) atTop
      (𝓝 (value z / (1-value z))) := by
    filter_upwards [below_one cyc ha hx] with z hz
    have l : Tendsto (fun n => 1 + (δ n - 1) * value z) atTop (𝓝 (1-value z)) := by
      simpa [sub_eq_add_neg] using ((lim.sub_const 1).mul_const (value z)).const_add 1
    exact tendsto_const_nhds.div l (sub_pos.mpr hz).ne'
  have m (n) := (integrable_kernel M a x (r n)).aestronglyMeasurable
  refine ⟨aestronglyMeasurable_of_tendsto_ae _ m t,lt_of_le_of_lt
    (le_trans ?_ (lintegral_liminf_le' (u:=atTop) (fun n => (m n).aemeasurable.enorm)))
    (lt_of_le_of_lt (liminf_le_of_frequently_le ?_) (ENNReal.ofReal_lt_top (r:=1)))⟩
  · exact (lintegral_congr_ae (by filter_upwards [t] with z h using h.enorm.liminf_eq.symm)).le
  refine Eventually.frequently (.of_forall fun n => ?_)
  rw [← ofReal_integral_norm_eq_lintegral_enorm (integrable_kernel M a x (r n))]
  apply ENNReal.ofReal_le_ofReal
  have e (z : Space M a x) : ‖kernel (r n) (value z)‖ = kernel (r n) (value z) :=
    Real.norm_of_nonneg (kernel_bounds (r n) (bounds z)).1
  simp_rw [e]
  exact (estimate cyc ha hx (r n)).trans
    (div_le_self zero_le_one (le_add_of_nonneg_right (r n).property.le))

end ModularSpectrum

end
end FromAxioms.RelativeGraph
