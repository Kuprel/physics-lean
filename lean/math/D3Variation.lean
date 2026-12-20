import math.D3Bound
import math.LocalVariation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The action on intervals and its first variation

Vary θ and ψ by independent differentiable time profiles f and g.
The on-shell first variation has only the endpoint term J Δg, so
the circular solutions are stationary for fixed endpoints.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open Real Filter Topology Set

abbrev Jet := ℝ × ℝ × ℝ

def density (N : ℝ) (x : Jet) := lagrangian N (sin x.1) x.2.1 x.2.2

def circular (θ : ℝ) : Jet := (θ,0,1)

theorem on_shell (N : ℝ) {θ : ℝ} (h : 0 < sin θ) : density N (circular θ) = 0 := by
  change lagrangian N (sin θ) 0 1 = 0
  rw [lagrangian,(rotating N h).1,sqrt_sq h.le]
  ring

theorem smooth (N : ℝ) {θ : ℝ} (h : 0 < sin θ) :
    ContDiffAt ℝ 1 (density N) (circular θ) := by
  have e : lapseSq (sin θ) 0 1 ≠ 0 := by rw [(rotating N h).1]; positivity
  unfold density lagrangian lapseSq
  fun_prop (disch := exact e)

theorem differential (N : ℝ) {θ : ℝ} (h : 0 < sin θ) (x : Jet) :
    fderiv ℝ (density N) (circular θ) x = N * sin θ ^ 2 * x.2.2 := by
  let D := fderiv ℝ (density N) (circular θ)
  have a : HasFDerivAt (density N) D (θ,0,1) := ((smooth N h).differentiableAt one_ne_zero).hasFDerivAt
  have b : 0 < lapseSq (sin θ) 0 1 := by rw [(rotating N h).1]; positivity
  have q : HasDerivAt (fun u => density N (circular u)) 0 θ := by
    apply (hasDerivAt_const θ (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [continuous_sin.continuousAt.eventually (Ioi_mem_nhds h)] with u hu
    exact on_shell N hu
  have e₁ : D (1,0,0) = 0 :=
    (a.comp_hasDerivAt (f := circular) θ ((hasDerivAt_id' θ).prodMk (hasDerivAt_const θ ((0,1):ℝ × ℝ)))).unique q
  have e₂ : D (0,1,0) = 0 := by
    have z := (a.comp_hasDerivAt (f := fun t : ℝ => (θ,t,(1:ℝ))) (0:ℝ) ((hasDerivAt_const 0 θ).prodMk
      ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 (1:ℝ))))).unique
        (polar_derivative N b)
    exact z.trans (by simp [polar])
  have e₃ : D (0,0,1) = N * sin θ ^ 2 :=
    ((a.comp_hasDerivAt (f := fun t : ℝ => (θ,(0:ℝ),t)) (1:ℝ) ((hasDerivAt_const 1 θ).prodMk
      ((hasDerivAt_const 1 (0:ℝ)).prodMk (hasDerivAt_id' (1:ℝ))))).unique
        (angular_derivative N b)).trans (rotating N h).2.2
  have split : x = x.1 • ((1,0,0):Jet) + x.2.1 • ((0,1,0):Jet) + x.2.2 • ((0,0,1):Jet) := by
    ext <;> simp
  change D x = _
  conv_lhs => rw [split]
  simp only [map_add,map_smul,e₁,e₂,e₃,mul_zero,zero_add,smul_eq_mul,mul_comm]

def varied (N θ a b : ℝ) (f g : ℝ → ℝ) (s : ℝ) :=
  ∫ t in a..b, density N (circular θ + s • (f t,deriv f t,deriv g t))

theorem first_variation (N : ℝ) {θ : ℝ} (h : 0 < sin θ) (a b : ℝ)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    HasDerivAt (varied N θ a b f g) (N * sin θ ^ 2 * (g b - g a)) 0 := by
  have c : Continuous (density N) := by unfold density lagrangian lapseSq; fun_prop
  have d := LocalVariation.integral c (smooth N h)
    (hf.continuous.prodMk ((hf.continuous_deriv le_rfl).prodMk
      (hg.continuous_deriv le_rfl))) a b
  apply d.congr_deriv
  simp only [differential N h]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (hg.differentiable one_ne_zero t).hasDerivAt)
    ((hg.continuous_deriv le_rfl).intervalIntegrable a b)]

theorem stationary (N : ℝ) {θ : ℝ} (h : 0 < sin θ) (a b : ℝ)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (e : g b = g a) :
    HasDerivAt (varied N θ a b f g) 0 0 := by
  simpa [e] using first_variation N h a b hf hg

end
end Theory.Giant
