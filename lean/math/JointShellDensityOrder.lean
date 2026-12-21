import math.JointShellSuppression

/-!
# Comparing spectral distributions using a common base measure

For conserved stress all the measures in the inequality live on
the same plane of mass and energy. Pass to a single null set for
each choice of the relative weight.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

open scoped ENNReal
variable {Z : Type} [MeasurableSpace Z] {μ ν ξ : Measure Z} {f g h : Z → ℝ≥0∞}

theorem density_order [SigmaFinite ξ] (b : Measurable f)
    (p : ξ.withDensity f ≤ ξ.withDensity g) : f ≤ᵐ[ξ] g := by
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite b
  intro s a _
  rw [← withDensity_apply _ a,← withDensity_apply _ a]
  exact p _

theorem density_add [SigmaFinite ξ] [SigmaFinite μ] [SigmaFinite ν]
    (a : μ ≪ ξ) (b : ν ≪ ξ) (i : Measurable f) (j : Measurable g) (k : Measurable h)
    (p : μ.withDensity f ≤ μ.withDensity g + ν.withDensity h) :
    μ.rnDeriv ξ * f ≤ᵐ[ξ] μ.rnDeriv ξ * g + ν.rnDeriv ξ * h := by
  apply density_order ((Measure.measurable_rnDeriv _ _).mul i)
  rw [withDensity_add_left ((Measure.measurable_rnDeriv _ _).mul j),
    withDensity_mul _ (Measure.measurable_rnDeriv _ _) i,
    withDensity_mul _ (Measure.measurable_rnDeriv _ _) j,
    withDensity_mul _ (Measure.measurable_rnDeriv _ _) k,
    Measure.withDensity_rnDeriv_eq _ _ a,Measure.withDensity_rnDeriv_eq _ _ b]
  exact p

variable {X : Type} [MeasurableSpace X] {D B A : Data X} {L : ℝ}

def weighted (k : ℝ → ℝ → ℝ) (y : ℝ × ℝ) := ENNReal.ofReal (k y.1 y.2 * exp (-y.2))

theorem mass_weight (D : Data X) (c : ℝ) (p : 0 ≤ c) :
    (massTerm D c p).distribution = D.pairs.withDensity (weighted fun x _ => c*x^2) := by
  ext s a
  have i := D.mass_meas.prodMk D.energy
  erw [Term.distribution,Measure.map_apply i a,withDensity_apply _ (i a),withDensity_apply _ a,
    Data.pairs,setLIntegral_map a (by unfold weighted; fun_prop) i]
  apply lintegral_congr
  intro z
  simp only [weighted,Term.density,massTerm,mul_assoc]

theorem time_weight (D : Data X) (c : ℝ) (p : 0 ≤ c) :
    (timeTerm D c p).distribution = D.pairs.withDensity (weighted fun _ t => c*t^2) := by
  ext s a
  have i := D.mass_meas.prodMk D.energy
  erw [Term.distribution,Measure.map_apply i a,withDensity_apply _ (i a),withDensity_apply _ a,
    Data.pairs,setLIntegral_map a (by unfold weighted; fun_prop) i]
  apply lintegral_congr
  intro z
  simp only [weighted,Term.density,timeTerm,mul_assoc]

def base (D B : Data X) := D.pairs+B.pairs

theorem base_finite (D B : Data X) : IsFiniteMeasure (base D B) := by
  let := D.pairs_supported.finite
  let := B.pairs_supported.finite
  unfold base
  infer_instance

theorem WardBalance.weight_bound (q : WardBalance D B A L) :
    D.pairs.rnDeriv (base D B) * weighted (fun _ t => 2*L^2*t^2) ≤ᵐ[base D B]
    D.pairs.rnDeriv (base D B) * weighted (fun x _ => (3+2*L^2)*x^2) +
    B.pairs.rnDeriv (base D B) * weighted (fun x _ => 3*L^4*x^2) := by
  let := D.pairs_supported.finite
  let := B.pairs_supported.finite
  let := base_finite D B
  refine density_add (Measure.absolutelyContinuous_of_le (show D.pairs ≤ base D B from fun _ => le_self_add))
    (Measure.absolutelyContinuous_of_le (show B.pairs ≤ base D B from fun _ => le_add_self))
    (by unfold weighted; fun_prop) (by unfold weighted; fun_prop) (by unfold weighted; fun_prop) ?_
  rw [← mass_weight B _ (by positivity),← mass_weight D _ (by positivity),
    ← time_weight D _ (by positivity),← Balance.laws q]
  exact fun _ => le_add_self

end
end Theory.JointShell
