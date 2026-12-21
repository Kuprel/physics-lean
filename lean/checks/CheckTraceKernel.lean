import checks.CheckTraceCoordinates
import math.TraceBounds

/-!
# Bounds for the real spacetime kernel in a fixed phase

Real smearing of the selected two-point function uses the same
energy distribution as the complex tensor identity.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open TraceHeat

def realKernel (W : Points 2 → ℂ) (z : Spacetime × Spacetime) := (W (points z)).re

def products (f g : 𝓢(Spacetime,ℝ)) : Fin 2 → YangMills.TestFunction :=
  ![complexify f,complexify g]

theorem real_bounded {W : Points 2 → ℂ} (c : Continuous W) (b : ∃ A, ∀ x, ‖W x‖ ≤ A) :
    Bounded (realKernel W) := by
  obtain ⟨A,k⟩ := b
  exact ⟨Complex.continuous_re.comp (c.comp continuous_points),
    A,fun z => (Complex.abs_re_le_norm _).trans (k (points z))⟩

theorem real_pair {W : Points 2 → ℂ} (c : Continuous W) (b : ∃ A, ∀ x, ‖W x‖ ≤ A)
    (f g : 𝓢(Spacetime,ℝ)) :
    pair (realKernel W) f g = (∫ x, W x * tensorTest (products f g) x).re := by
  obtain ⟨A,k⟩ := b
  let H (z : Spacetime × Spacetime) := W (points z) * ((f z.1 * g z.2 : ℝ) : ℂ)
  have i : Integrable H :=
    (f.integrable.mul_prod g.integrable).ofReal.bdd_mul
      (c.comp continuous_points).aestronglyMeasurable (ae_of_all _ (fun z => k (points z)))
  have a : (∫ x, W x * tensorTest (products f g) x) = ∫ z, H z := by
    rw [integrate]
    apply integral_congr_ae
    filter_upwards with z
    dsimp only [H]
    rw [tensorTest,Fin.prod_univ_two,Complex.ofReal_mul]
    rfl
  rw [a]
  refine Eq.trans ?_ (integral_re i)
  apply integral_congr_ae
  filter_upwards with z
  change realKernel W z * _ = (H z).re
  dsimp only [H]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rfl

def kernel (P : Phases T) (r : ℝ) := realKernel (wave P r)

theorem test_eq (f : 𝓢(Spacetime,ℝ)) : products f f = tests (complexify f) := by
  funext i
  fin_cases i
  · apply SchwartzMap.ext
    intro x
    change complexify f x = star (complexify f x)
    simp [complexify_eq]
  rfl

theorem data (h : T.Reconstructed) (b : T.TraceTest) (P : Phases T) {m : ℝ}
    (d : Disjoint (operatorEnergies T) (Ioo 0 m)) : Data (kernel P) m := by
  have a := regular h P
  have u (r) (p : 0 < r) : ∃ A, ∀ x, ‖wave P r x‖ ≤ A := by
    obtain ⟨A,e⟩ := a.strip _ p
    exact ⟨A,e _ le_rfl⟩
  refine ⟨fun r p => real_bounded (a.regular _ p) (u r p),fun f => ?_⟩
  refine ⟨law T (complexify f),law_finite _ _,law_positive h b _,law_above h b _ d,fun r p => ?_⟩
  rw [TraceHeat.reading,kernel,real_pair (a.regular _ p) (u r p),test_eq,
    tensor_formula h b P _ p,Complex.ofReal_re]

theorem zero_data (h : T.Reconstructed) (b : T.TraceTest) (P : Phases T) :
    Data (kernel P) 0 :=
  data h b P (by simp)

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.realKernel
#print axioms WilsonPublicCheck.Trace.products
#print axioms WilsonPublicCheck.Trace.real_bounded
#print axioms WilsonPublicCheck.Trace.real_pair
#print axioms WilsonPublicCheck.Trace.kernel
#print axioms WilsonPublicCheck.Trace.test_eq
#print axioms WilsonPublicCheck.Trace.data
#print axioms WilsonPublicCheck.Trace.zero_data
