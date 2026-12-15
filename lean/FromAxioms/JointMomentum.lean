import FromAxioms.TranslationCoordinates
import FromAxioms.VectorMeasure
import FromAxioms.MomentumProjection

/-!
# The joint momentum measure from strong continuity

A vector state on the compact spectrum pushes forward along the four
inverse Cayley coordinates. Away from a null set the character law
holds simultaneously for every translation. This supplies exactly the
input for the orthogonal projections constructed in `MomentumProjection`.
-/
namespace FromAxioms.JointMomentum

open MeasureTheory Complex SpinFrame TranslationCoordinates TranslationAlgebra
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (T : Action E)

scoped instance : MeasurableSpace (Spectrum T) := borel _
scoped instance : BorelSpace (Spectrum T) := ⟨rfl⟩

def coord (i : Fin 4) : Parameter := ContinuousLinearMap.proj i

theorem expand (L : Parameter) (p : Four) : L p = ∑ i, L (Pi.single i 1) * p i := by
  have e : (∑ i, p i • (Pi.single i 1 : Four)) = p := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have d := congrArg L e
  simp only [map_sum, map_smul, smul_eq_mul] at d
  rw [← d]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem separate (L : Parameter) : L = ∑ i, L (Pi.single i 1) • coord i := by
  ext x
  rw [expand L, sum_apply]
  exact Finset.sum_congr rfl fun i _ => rfl

def momentum (u : Spectrum T) : Four := fun i => frequency T (coord i) u

theorem measurable_frequency (L : Parameter) : Measurable (frequency T L) :=
  measurable_re.comp ((b T L).continuous.measurable.div (r T L).continuous.measurable)

theorem measurable : Measurable (momentum T) :=
  measurable_pi_lambda _ fun i => measurable_frequency T (coord i)

theorem sum_law (f : Fin 4 → Parameter) (s : Finset (Fin 4)) (u : Spectrum T) :
    wave T (∑ i ∈ s, f i) u = ∏ i ∈ s, wave T (f i) u := by
  induction s using Finset.induction_on with
  | empty =>
    have hz : wave T 0 = 1 := by
      apply faithful T
      rw [wave_at, map_one]
      exact ContinuousLinearMap.ext T.zero
    simp [hz]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, wave_add, ContinuousMap.mul_apply, ih]

def Regular (u : Spectrum T) := ∀ i, r T (coord i) u ≠ 0

theorem character (u : Spectrum T) (h : Regular T u) (L : Parameter) :
    wave T L u = exp (↑(L (momentum T u)) * I) := by
  conv_lhs => rw [separate L]
  rw [sum_law, expand L, ofReal_sum, Finset.sum_mul, exp_sum]
  exact Finset.prod_congr rfl fun i _ => phase T (coord i) _ u (h i)

abbrev compactLaw (x : E) := VectorMeasure.law (calculus T) x

theorem denominator (x : E) (L : Parameter) : ∀ᵐ u ∂compactLaw T x, r T L u ≠ 0 :=
  VectorMeasure.ae_ne_zero _ _ _ (model T L).dense

theorem regular (x : E) : ∀ᵐ u ∂compactLaw T x, Regular T u :=
  ae_all_iff.mpr fun i => denominator T x (coord i)

def law (x : E) : Measure Four := (compactLaw T x).map (momentum T)

instance finite (x : E) : IsFiniteMeasure (law T x) := by unfold law; infer_instance

theorem characteristic (x : E) (L : Parameter) :
    charFunDual (law T x) L = ⟪x, T.U L x⟫_ℂ := by
  have c : Continuous (fun p => exp (↑(L p) * I)) := by fun_prop
  rw [charFunDual_apply, law, integral_map (measurable T).aemeasurable c.aestronglyMeasurable]
  calc
    _ = ∫ u, wave T L u ∂compactLaw T x :=
      integral_congr_ae ((regular T x).mono fun u h => (character T u h L).symm)
    _ = _ := by rw [VectorMeasure.integral, wave_at]; rfl

theorem unique (x : E) {μ : Measure Four} [IsFiniteMeasure μ]
    (e : ∀ L, charFunDual μ L = ⟪x, T.U L x⟫_ℂ) : μ = law T x :=
  Measure.ext_of_charFunDual (funext fun L => (e L).trans (characteristic T x L).symm)

def data : TranslationSpectrum.Data Four E where
  T := T.U
  zero := T.zero
  add := T.add
  μ := law T
  finite := finite T
  spectral := characteristic T

/-- The joint spectral measure, acting on the original Hilbert space. -/
def P {s : Set Four} (hs : MeasurableSet s) := MomentumProjection.P (data T) hs

theorem spectral :
    (∀ x, P T MeasurableSet.univ x = x) ∧
    (∀ {s : Set Four} (hs : MeasurableSet s), IsSelfAdjoint (P T hs)) ∧
    (∀ {s t : Set Four} (hs : MeasurableSet s) (ht : MeasurableSet t) x,
      P T hs (P T ht x) = P T (hs.inter ht) x) ∧
    (∀ (s : ℕ → Set Four) (hs : ∀ n, MeasurableSet (s n))
       (_ : Pairwise (Function.onFun Disjoint s)) (x : E),
       HasSum (fun n => P T (hs n) x) (P T (MeasurableSet.iUnion hs) x)) ∧
    (∀ {s : Set Four} (hs : MeasurableSet s) x, ‖P T hs x‖ ^ 2 = (law T x).real s) ∧
    ∀ x L, charFunDual (law T x) L = ⟪x, T.U L x⟫_ℂ :=
  ⟨MomentumProjection.univ _, fun hs => MomentumProjection.self_adjoint _ hs,
    fun hs ht => MomentumProjection.intersection _ hs ht,
    fun _ hs d => MomentumProjection.countable _ hs d, fun hs => MomentumProjection.sq_norm _ hs,
    characteristic T⟩

end
end FromAxioms.JointMomentum
