import FromAxioms.NullWedgeCuts
import FromAxioms.SmoothCutReduction

/-!
# Entropy recovery on scalar wedges

A past translate of a preparation still commutes with the wedge. This
is the half-sided property needed for smoothing at the earliest cut.
-/
namespace FromAxioms.NullWedge
noncomputable section
open WedgeTest WedgeCorrelation WeylVacuum CutEntropy RelativeGraph MeasureTheory
open scoped ClosedSubmodule InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Spectrum} (V : Vacuum S H)

theorem mem_left (t : ℝ) (B : H →L[ℂ] H) :
    B ∈ left V t ↔ ∀ f, (shifted V t).W f * B = B * (shifted V t).W f := by
  rw [left,VonNeumannAlgebra.mem_commutant_iff]
  refine ⟨fun h f => h _ (VacuumAlgebra.gen (WeylVacuum.family (shifted V t)) f),?_⟩
  intro h T ht
  apply Eq.symm
  apply ((VacuumAlgebra.mem (WeylVacuum.family (shifted V t))).mp ht) B
  rintro _ ⟨f,rfl⟩
  exact h f

theorem covariance (s t : ℝ) (f : Test) :
    (translateBy V s).conjStarAlgEquiv ((shifted V t).W f) = (shifted V (s+t)).W f := by
  apply ContinuousLinearMap.ext
  intro x
  change translateBy V s (translateBy V t (V.W f
    ((translateBy V t).symm ((translateBy V s).symm x)))) =
    translateBy V (s+t) (V.W f ((translateBy V (s+t)).symm x))
  rw [inverse,inverse,inverse,group,group,neg_add_rev]

theorem move_left {B : H →L[ℂ] H} {t : ℝ} (hb : B ∈ left V t) (s : ℝ) :
    (motion V).move B s ∈ left V (s+t) := by
  rw [mem_left]
  have m : (motion V).move B s = (translateBy V s).conjStarAlgEquiv B := by
    apply ContinuousLinearMap.ext
    intro x
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,inverse]
    rfl
  intro f
  rw [m,← covariance,← map_mul,← map_mul,(mem_left V t B).mp hb f]

theorem backward (t : ℝ) : (motion V).Backward (left V t) :=
  fun _ hb s hs => growing V (show s+t ≤ t by linarith) (move_left V hb s)

theorem reduction (x : States H) {h : ℝ} (hh : 0 ≤ h)
    (i : Integrable ((graphs V).deficit x (-h)) spectralMeasure)
    (reg : ∀ y : States H, (∃ B : (left V (-h)).toStarSubalgebra, y.val = B.val V.Ω) →
      Differentiable ℝ (fun t => translateBy V t y.val) →
      ∀ E, Energy (translateBy V) y.val E →
      ∃ (w : States H) (L : ℝ → ℝ), Same (left V (-h)).commutant w.val y.val ∧
        Nonempty (Motion.Regular (motion V) w.val ((graphs V).entropy spectralMeasure w) L h)) :
    2 * (graphs V).entropy spectralMeasure x 0 ≤
      (graphs V).entropy spectralMeasure x (-h) + (graphs V).entropy spectralMeasure x h :=
  (smooth_reduction (N:=left V) (A:=motion V) (growing V) V.Ω (norm_vacuum V)
    (cyclic V) (strong V) (vacuum V) x hh (backward V _) i reg).midpoint

end
end FromAxioms.NullWedge
