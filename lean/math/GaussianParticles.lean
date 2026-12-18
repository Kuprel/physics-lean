import math.VacuumRestriction
import math.ConnectedSpectrum
import Mathlib.MeasureTheory.Group.Convolution

/-!
# One and two identical quanta in any Gaussian field

Subtract the vacuum from the vector created by applying a test twice.
Wick's two remaining contractions give two copies of the convolution
of the single-particle law. The factor of two is present because the
vectors are not normalized.
-/
namespace Theory.GaussianParticles
noncomputable section
open MeasureTheory GramCompletion Filter SpinFrame WightmanDomain TranslationAlgebra
  ConnectedSpectrum SpectralCharacters
open scoped InnerProductSpace ComplexConjugate

theorem sum_transform (μ ν : Measure Four) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (L : Parameter) :
    charFunDual (μ + ν) L = charFunDual μ L + charFunDual ν L := by
  have h (ρ : Measure Four) [IsFiniteMeasure ρ] : Integrable (e L) ρ :=
    (integrable_const (1:ℝ)).mono' (continuous_e L).aestronglyMeasurable
      (ae_of_all _ fun x => le_of_eq (unit L x))
  exact integral_add_measure (h _) (h _)

variable {T H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (f : T → H)

theorem four (i j : T) :
    (gaussian f).W [i,i,j,j] = ⟪f i,f i⟫_ℂ * ⟪f j,f j⟫_ℂ +
      (⟪f i,f j⟫_ℂ * ⟪f i,f j⟫_ℂ + ⟪f i,f j⟫_ℂ * ⟪f i,f j⟫_ℂ) := by
  rw [gaussian_wick]
  simp [FreeField.wick,FreeField.pair,FreeField.contract]

def double (M : Model (gaussian f).core) (i : T) :=
  IsolatedMass.connected (Ω M).val (M.j (ket [i,i]))

theorem odd_three (i j k : T) : (gaussian f).W [i,j,k] = 0 := by
  rw [gaussian_wick]
  simp [FreeField.wick,FreeField.pair,FreeField.contract]

theorem orthogonal (M : Model (gaussian f).core) (i : T) :
    ⟪(Ω M).val,M.j (ket [i])⟫_ℂ = 0 := by
  change ⟪M.j (ket []),M.j (ket [i])⟫_ℂ = _
  rw [correlation,List.reverse_nil,List.nil_append,gaussian_wick]
  rfl

variable [MulAction Shift T] {M : Model (gaussian f).core} (D : Motion M Shift)
  (h : ∀ l r : List T, Continuous (fun g : Shift => (gaussian f).W (l ++ r.map (g • ·))))

theorem double_law (i : T) :
    let U := translations D h
    let μ := JointMomentum.law U (M.j (ket [i]))
    JointMomentum.law U (double f M i) = (μ ∗ μ) + (μ ∗ μ) := by
  intro U μ
  apply Measure.ext_of_charFunDual
  funext L
  let g : Shift := Multiplicative.ofAdd L
  have e : ⟪(Ω M).val,M.j (ket [i,i])⟫_ℂ = ⟪f i,f i⟫_ℂ := by
    change ⟪M.j (ket []),M.j (ket [i,i])⟫_ℂ = _
    rw [correlation,List.reverse_nil,List.nil_append,gaussian_wick,FreeField.wick_two]
  have a : charFunDual μ L = ⟪f i,f (g • i)⟫_ℂ := by
    rw [JointMomentum.characteristic]
    change ⟪M.j (ket [i]),D.U g (M.j (ket [i]))⟫_ℂ = _
    rw [D.coefficient]
    change (gaussian f).W [i,g • i] = _
    rw [gaussian_wick,FreeField.wick_two]
  have b : ⟪f (g • i),f (g • i)⟫_ℂ = ⟪f i,f i⟫_ℂ := by
    have v := (D.U g).inner_map_map (𝕜 := ℂ) (M.j (ket [i])) (M.j (ket [i]))
    rw [D.acts,transform_ket,correlation,correlation] at v
    change (gaussian f).W [g • i,g • i] = (gaussian f).W [i,i] at v
    rwa [gaussian_wick,gaussian_wick,FreeField.wick_two,FreeField.wick_two] at v
  rw [sum_transform,charFunDual_conv,a,JointMomentum.characteristic,
    show U.U L = D.U g from rfl,double,subtract_vacuum _ _ _ (D.vacuum g) (normalized M),
    e,D.coefficient,inner_conj_symm]
  change (gaussian f).W [i,i,g • i,g • i] - _ = _
  rw [four,b,add_sub_cancel_left]

theorem separate (i j : T) (g : Shift) :
    ⟪M.j (ket [i]),D.U g (double f M j)⟫_ℂ = 0 := by
  have orth : ⟪M.j (ket [i]),(Ω M).val⟫_ℂ = 0 := by
    rw [← inner_conj_symm,orthogonal,map_zero]
  rw [double,IsolatedMass.connected,map_sub,map_smul,D.vacuum,inner_sub_right,
    inner_smul_right,orth,mul_zero,sub_zero,D.coefficient]
  exact odd_three f i (g • j) (g • j)

/-- The two terms can be made from different real test functions. -/
theorem mixed (i j : T) :
    let U := translations D h
    JointMomentum.law U (M.j (ket [i]) + double f M j) =
      JointMomentum.law U (M.j (ket [i])) + JointMomentum.law U (double f M j) := by
  intro U
  apply Measure.ext_of_charFunDual
  funext L
  have a (K : Parameter) : ⟪M.j (ket [i]),U.U K (double f M j)⟫_ℂ = 0 :=
    separate f D i j (.ofAdd K)
  have b : ⟪double f M j,U.U L (M.j (ket [i]))⟫_ℂ = 0 := by
    rw [← (U.U (-L)).inner_map_map (𝕜 := ℂ),← U.add,neg_add_cancel,U.zero,
      ← inner_conj_symm,a,map_zero]
  rw [sum_transform,JointMomentum.characteristic,JointMomentum.characteristic,
    JointMomentum.characteristic,map_add,inner_add_right,inner_add_left,inner_add_left,
    a,b,add_zero,zero_add]

end
end Theory.GaussianParticles
