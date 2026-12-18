import math.QuadrupoleAverage
import math.Raychaudhuri

/-! # Weak stress-energy conservation and the mass quadrupole -/
namespace Theory.QuadrupoleSource
open Matrix MeasureTheory SolidAngle Raychaudhuri
open TransverseTrace (M stf TT)
open scoped Matrix.Norms.Operator
noncomputable section
abbrev J := Fin 3

/-- A spatial test together with its three partial derivatives. For spatially
compact sources one can use tests that do not vanish at infinity. -/
structure Test where
  f : V → ℝ
  d : J → V → ℝ
  cont : Continuous f
  partials : ∀ i, Continuous (d i)
  diff : ∀ x i, HasDerivAt (fun u : ℝ => f (x + u • axis i)) (d i x) 0

def coord (i : J) : Test where
  f x := x i
  d k _ := δ i k
  cont := by fun_prop
  partials _ := continuous_const
  diff x k := by
    simpa [axis, PiLp.single_apply,δ,eq_comm] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (axis k i)).const_add (x i))

def monomial (i j : J) : Test where
  f x := x i * x j
  d k x := δ i k * x j + x i * δ j k
  cont := by fun_prop
  partials _ := by fun_prop
  diff x k := by
    simpa [coord] using ((coord i).diff x k).fun_mul ((coord j).diff x k)

/-- Local mass and momentum continuity equations in weak form. The flux
of momentum is symmetric. All moments of interest exist. -/
structure Source where
  ρ : ℝ → V → ℝ
  p : ℝ → V → J → ℝ
  T : ℝ → V → M
  symm : ∀ t x, (T t x)ᵀ = T t x
  massFinite : ∀ t (f : Test), Integrable fun x => ρ t x * f.f x
  momentumFinite : ∀ t i (f : Test), Integrable fun x => p t x i * f.f x
  continuity : ∀ t (f : Test), HasDerivAt (fun s => ∫ x, ρ s x * f.f x)
    (∫ x, ∑ k, p t x k * f.d k x) t
  balance : ∀ t i (f : Test), HasDerivAt (fun s => ∫ x, p s x i * f.f x)
    (∫ x, ∑ k, T t x i k * f.d k x) t

namespace Source
variable (s : Source)

def moment (t : ℝ) : M := of fun i j => ∫ x, s.ρ t x * (x i * x j)
def mixed (t : ℝ) : M := of fun i j => ∫ x, s.p t x i * x j
def stress (t : ℝ) : M := of fun i j => ∫ x, s.T t x i j

theorem first (t : ℝ) :
    HasDerivAt s.moment (s.mixed t + (s.mixed t)ᵀ) t := by
  refine (hasDerivAt_matrix_iff _ _ _).mpr fun i j => ?_
  have h := s.continuity t (monomial i j)
  have e (x : V) : (∑ k, s.p t x k * (monomial i j).d k x) =
      s.p t x i * x j + s.p t x j * x i := by
    simp [monomial,δ,mul_add,Finset.sum_add_distrib,ite_mul,mul_ite]
  simp_rw [e] at h
  have hi (a b : J) : Integrable fun x : V => s.p t x a * x b :=
    s.momentumFinite t a (coord b)
  rw [integral_add (hi i j) (hi j i)] at h
  exact h

theorem second (t : ℝ) :
    HasDerivAt (fun u => s.mixed u + (s.mixed u)ᵀ) ((2:ℝ) • s.stress t) t := by
  have h (i j : J) : HasDerivAt (fun u => s.mixed u i j) (s.stress t i j) t := by
    simpa [mixed,stress,coord,δ,mul_ite] using s.balance t i (coord j)
  refine (hasDerivAt_matrix_iff _ _ _).mpr fun i j => ?_
  have e : s.stress t j i = s.stress t i j := by
    simp only [stress,of_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      congrArg (fun A : M => A i j) (s.symm t x))
  simpa only [e,Matrix.add_apply,transpose_apply,Matrix.smul_apply,smul_eq_mul,two_mul] using
    (h i j).fun_add (h j i)

def Q (t : ℝ) := stf (s.moment t)

def removeTrace : M →L[ℝ] M := LinearMap.toContinuousLinearMap
  { toFun := stf
    map_add' := by
      intro A B
      simp only [stf,trace_add,add_div,add_smul]
      abel
    map_smul' := by
      intro a A
      simp only [stf,trace_smul,RingHom.id_apply,smul_eq_mul,smul_sub,smul_smul,mul_div_assoc] }

theorem acceleration (t : ℝ) :
    deriv (deriv s.Q) t = stf ((2:ℝ) • s.stress t) := by
  have h : deriv s.Q = fun u => removeTrace (s.mixed u + (s.mixed u)ᵀ) :=
    funext fun u => (removeTrace.hasFDerivAt.comp_hasDerivAt u (s.first u)).deriv
  rw [h]
  exact (removeTrace.hasFDerivAt.comp_hasDerivAt t (s.second t)).deriv

end Source
end
end Theory.QuadrupoleSource
