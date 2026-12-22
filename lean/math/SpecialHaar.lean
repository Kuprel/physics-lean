import math.HaarTrace

/-!
# The actual special unitary matrix group with its Haar probability

Use Mathlib's determinant-one unitary matrices. Compactness follows
entry by entry from the row identities and closedness. Probability
normalization is on the entire group.
-/
namespace Theory.SpecialColour
noncomputable section
set_option autoImplicit false
open Matrix MeasureTheory Set
open scoped ComplexConjugate

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev SU (n : ℕ) := ↥(Matrix.specialUnitaryGroup (Fin n) ℂ)

variable {n : ℕ}

def standard (n : ℕ) : SU n →* Mat n := (Matrix.specialUnitaryGroup (Fin n) ℂ).subtype

theorem row_norm (M : Mat n) (h : M ∈ unitaryGroup (Fin n) ℂ) (i : Fin n) :
    ∑ k, ‖M i k‖^2 = 1 := by
  have e := congrArg (fun A : Mat n => A i i) (Matrix.mem_unitaryGroup_iff.mp h)
  apply Complex.ofReal_injective
  simp only [Matrix.star_eq_conjTranspose,Matrix.mul_apply,conjTranspose_apply,
    Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Matrix.one_apply_eq] at e
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  exact e

theorem entry (M : Mat n) (h : M ∈ unitaryGroup (Fin n) ℂ) (i j : Fin n) :
    ‖M i j‖ ≤ 1 := by
  have a := Finset.single_le_sum (f := fun k => ‖M i k‖^2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  rw [row_norm M h i] at a
  nlinarith

theorem closed (n : ℕ) : IsClosed (specialUnitaryGroup (Fin n) ℂ : Set (Mat n)) := by
  have m : IsClosed {A : Mat n | A.det = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  exact isClosed_unitary.inter m

theorem compact (n : ℕ) : IsCompact (specialUnitaryGroup (Fin n) ℂ : Set (Mat n)) := by
  apply (isCompact_closedBall (0:ℂ) 1).matrix.of_isClosed_subset (closed n)
  intro M h i j
  rw [Metric.mem_closedBall,dist_zero_right]
  exact entry M (mem_specialUnitaryGroup_iff.mp h).1 i j

instance compactSU : CompactSpace (SU n) := isCompact_iff_compactSpace.mp (compact n)

instance topologicalSU : IsTopologicalGroup (SU n) where
  continuous_mul := continuous_mul
  continuous_inv := continuous_induced_rng.mpr continuous_subtype_val.star

instance secondSU : SecondCountableTopology (SU n) :=
  inferInstanceAs (SecondCountableTopology
    {M : Fin n → Fin n → ℂ // Matrix.of M ∈ specialUnitaryGroup (Fin n) ℂ})

scoped instance measurableSU : MeasurableSpace (SU n) := borel _
scoped instance borelSU : BorelSpace (SU n) := ⟨rfl⟩

def haar (n : ℕ) : Measure (SU n) :=
  Measure.haarMeasure (⟨⟨univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts (SU n))

instance haar_prob : IsProbabilityMeasure (haar n) where
  measure_univ := Measure.haarMeasure_self (K₀ :=
    (⟨⟨univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts (SU n)))

instance haar_invariant : Measure.IsHaarMeasure (haar n) := by unfold haar; infer_instance


instance haar_right : (haar n).IsMulRightInvariant := by
  constructor
  intro g
  have : IsProbabilityMeasure ((haar n).map (· * g)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

instance haar_inv : (haar n).IsInvInvariant := by
  have : IsProbabilityMeasure (haar n).inv :=
    Measure.isProbabilityMeasure_map (f := Inv.inv) (by fun_prop)
  have : Measure.IsHaarMeasure (haar n).inv := {}
  exact ⟨Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩


end
end Theory.SpecialColour
