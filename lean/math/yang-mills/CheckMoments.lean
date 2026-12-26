import CheckHamiltonian
import math.WilsonMoments

/-!
# Three time samples of a single field word

The real-time test uses a Gaussian probability average of the original
autocorrelation. The Laplace test uses the positive energy marginal. Both
detect exactly the same open interval, including continuous spectrum.
Compact supports, word lengths and test indices may depend on the word.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open YangMills
variable {g : GaugeGroup} {C : WilsonFamily g}

section
variable {T : Hierarchy C}

instance energy_finite (T : Hierarchy C) (x : T.H.carrier) : IsFiniteMeasure (energyLaw T x) := by
  unfold energyLaw
  infer_instance

theorem energy_law_nonnegative (h : T.Reconstructed) (x : T.H.carrier) :
    ∀ᵐ e ∂energyLaw T x, 0 ≤ e := by
  have b := StoneSupport.support_ae (spectrum T) x
  rw [ae_iff,energyLaw,Measure.map_apply (show Measurable time from (spectrum T).measurable)
    (show MeasurableSet {e : ℝ | ¬ 0 ≤ e} from measurableSet_Ici.compl)]
  exact ae_iff.mp (b.mono fun _ he => energy_nonneg h he)

theorem energyLaw_null_iff {s : Set ℝ} (ms : MeasurableSet s) (x : T.H.carrier) :
    energyLaw T x s = 0 ↔ T.theory.energyMomentum.projection (time ⁻¹' s) x = 0 := by
  let P := T.theory.energyMomentum
  have m : Measurable time := (spectrum T).measurable
  have a := P.diagonalIdentity (m ms) x
  have k := (P.projection (time ⁻¹' s)).adjoint_inner_left (P.projection (time ⁻¹' s) x) x
  rw [P.selfAdjoint (m ms),← ContinuousLinearMap.comp_apply,
    P.intersection (m ms) (m ms),inter_self,inner_self_eq_norm_sq_to_K] at k
  have b : (P.diagonal x).real (time ⁻¹' s) = ‖P.projection (time ⁻¹' s) x‖^2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow]
    exact a.trans k.symm
  rw [energyLaw,Measure.map_apply m ms,← measureReal_eq_zero_iff (by finiteness)]
  change (P.diagonal x).real (time ⁻¹' s) = 0 ↔ _
  rw [b,sq_eq_zero_iff,norm_eq_zero]

end

section
variable {T : Hierarchy C}

/-- It suffices to test individual words. No bounds on sums, degree,
coefficients, generator domains, or support radii are required. -/
theorem compact_gap_window (h : T.Reconstructed) {s : Set ℝ} (o : IsOpen s) :
    Disjoint (operatorEnergies T) s ↔
    ∀ w : Word T, CompactWord T w → energyLaw T (T.theory.fields.vector w).val s = 0 := by
  rw [generator_spectrum h]
  constructor
  · intro d w _
    by_contra nz
    obtain ⟨a,ha,hs⟩ := Measure.nonempty_inter_support_of_pos (pos_of_ne_zero nz)
    exact disjoint_left.mp d (support_subset T _ hs) ha
  · intro v
    let P := T.theory.energyMomentum.projection (time ⁻¹' s)
    have k : Submodule.span ℂ {x : T.H.carrier | ∃ w : Word T, CompactWord T w ∧
        x = (T.theory.fields.vector w).val} ≤ LinearMap.ker P.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨w,a,rfl⟩
      exact (energyLaw_null_iff o.measurableSet _).mp (v w a)
    have cl : IsClosed (LinearMap.ker P.toLinearMap : Set T.H.carrier) :=
      isClosed_eq P.continuous continuous_const
    have sub : energies T ⊆ sᶜ := by
      apply closure_minimal _ o.isClosed_compl
      apply iUnion_subset
      intro x e he es
      have z : P x = 0 := closure_minimal k cl (compact_cyclic h x)
      have p := (Measure.mem_support_iff_forall e).mp he s (o.mem_nhds es)
      exact p.ne' ((energyLaw_null_iff o.measurableSet x).mpr z)
    exact disjoint_left.mpr fun _ he => sub he

end

section
open WilsonMoments

/-- Autocorrelation of a single, possibly non-Hermitian, smeared product. -/
def autocorrelation (T : Hierarchy C) (w : Word T) (t : ℝ) : ℝ :=
  let x := (T.theory.fields.vector w).val
  (⟪x,T.theory.translations.operator (WilsonTime.along t) x⟫_ℂ).re

def realSamples (T : Hierarchy C) (w : Word T) (τ : ℝ) :=
  average τ (autocorrelation T w)

/-- Laplace samples at times n τ log 2, retaining the vacuum component. -/
def laplaceSamples (T : Hierarchy C) (w : Word T) (τ : ℝ) (n : ℕ) :=
  ∫ e, Real.exp (-(n * (τ * Real.log 2) * e)) ∂energyLaw T (T.theory.fields.vector w).val

variable {T : Hierarchy C} {τ : ℝ}

theorem autocorrelation_eq (h : T.Reconstructed) (w : Word T) :
    autocorrelation T w =
      (fun t => (charFun (energyLaw T (T.theory.fields.vector w).val) t).re) := by
  funext t
  let x := (T.theory.fields.vector w).val
  rw [time_coefficient h]
  change _ = (⟪x,T.theory.translations.operator (WilsonTime.along (- -t)) x⟫_ℂ).re
  rw [neg_neg]
  rfl

theorem laplaceSamples_eq (T : Hierarchy C) (w : Word T) (τ : ℝ) :
    laplaceSamples T w τ =
      sample (energyLaw T (T.theory.fields.vector w).val) (fun e => weight (τ*e)) := by
  funext n
  unfold laplaceSamples sample weight
  apply integral_congr_ae
  filter_upwards with e
  rw [← Real.exp_natCast_mul]
  congr 1
  ring

theorem real_samples_gap (h : T.Reconstructed) (ht : 0 < τ) :
    Disjoint (operatorEnergies T) (Ioo 0 τ⁻¹) ↔
      ∀ w : Word T, CompactWord T w → Halves (realSamples T w τ) := by
  rw [compact_gap_window h isOpen_Ioo]
  apply forall_congr'
  intro w
  apply forall_congr'
  intro _
  rw [realSamples,autocorrelation_eq h,average_criterion _ (energy_law_nonnegative h _) ht]

theorem laplace_samples_gap (h : T.Reconstructed) (ht : 0 < τ) :
    Disjoint (operatorEnergies T) (Ioo 0 τ⁻¹) ↔
      ∀ w : Word T, CompactWord T w → Halves (laplaceSamples T w τ) := by
  rw [compact_gap_window h isOpen_Ioo]
  apply forall_congr'
  intro w
  apply forall_congr'
  intro _
  rw [laplaceSamples_eq]
  exact (laplace_iff (E := id) measurable_id (energy_law_nonnegative h _) ht).symm

end

section
open WilsonMoments

variable {T : Hierarchy C}

/-- Any failure of the proposed window is visible on a single product,
both in Gaussian real time and in Laplace time. Neither test succeeds
even sporadically at sufficiently large indices for this product. -/
theorem violates_window (h : T.Reconstructed) {τ : ℝ} (ht : 0 < τ)
    (bad : ¬ Disjoint (operatorEnergies T) (Ioo 0 τ⁻¹)) :
    ∃ w : Word T, CompactWord T w ∧ ∀ᶠ n in atTop,
      let R := realSamples T w τ
      let L := laplaceSamples T w τ
      R n - R (n+1) < 2 * (R (n+1) - R (n+2)) ∧
      L n - L (n+1) < 2 * (L (n+1) - L (n+2)) := by
  rw [compact_gap_window h isOpen_Ioo] at bad
  push Not at bad
  obtain ⟨w,cw,p⟩ := bad
  have a : ¬ Halves (realSamples T w τ) := by
    rw [realSamples,autocorrelation_eq h,average_criterion _ (energy_law_nonnegative h _) ht]
    exact p
  have b : ¬ Halves (laplaceSamples T w τ) := by
    rw [laplaceSamples_eq]
    exact mt (laplace_iff (E := id) measurable_id (energy_law_nonnegative h _) ht).mp p
  refine ⟨w,cw,?_⟩
  filter_upwards [not_frequently.mp a,not_frequently.mp b] with n hn kn
  exact ⟨lt_of_not_ge hn,lt_of_not_ge kn⟩

theorem common_time_iff_samples (h : T.Reconstructed) :
    CommonTime T ↔ ∃ τ : ℝ, 0 < τ ∧ ∀ w : Word T,
      CompactWord T w → Halves (realSamples T w τ) := by
  have k : CommonTime T ↔ (spectrum T).Gap := (local_criterion h).symm
  rw [k,← energies_gap T,← generator_spectrum h]
  constructor
  · rintro ⟨d,hd,a⟩
    refine ⟨d⁻¹,inv_pos.mpr hd,(real_samples_gap h (inv_pos.mpr hd)).mp ?_⟩
    rwa [inv_inv]
  · rintro ⟨τ,ht,a⟩
    exact ⟨τ⁻¹,inv_pos.mpr ht,(real_samples_gap h ht).mpr a⟩

end

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.real_samples_gap
#print axioms WilsonPublicCheck.laplace_samples_gap
#print axioms WilsonPublicCheck.violates_window
#print axioms WilsonPublicCheck.common_time_iff_samples
