import math.QuadrupoleRadiation
import math.GeodesicVariation

/-! # Free test masses, the TT waveform and its radiated power -/
namespace Theory.QuadrupoleSource
open Matrix MeasureTheory SolidAngle QuadrupoleAverage Real Raychaudhuri
open TransverseTrace (M TT value)
open GeodesicVariation (ChartMatrix)
open Curvature (smoothD leviCivita)
open scoped Matrix.Norms.Operator
noncomputable section

/-- In synchronous coordinates every fixed spatial coordinate is in free
fall. These are the only connection entries in its geodesic equation. -/
theorem free_fall (g gi : ChartMatrix 4)
    (h : ∀ i j, smoothD 4 i (g j 0) = 0) (a : Fin 4) :
    leviCivita (smoothD 4) g gi 0 a 0 = 0 := by
  simp [leviCivita,h]

/-- First variation of the fractional length of a unit arm in the
long-wavelength metric, taken at zero wave amplitude. -/
theorem strain (h : M) (u : TransverseTrace.V) (hu : u ⬝ᵥ u = 1) :
    HasDerivAt (fun a : ℝ => √(value (1 + a • h) u) - 1) (value h u / 2) 0 := by
  have e (a : ℝ) : value (1 + a • h) u = 1 + a * value h u := by
    rw [value,add_mulVec,one_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,hu,smul_eq_mul,value]
  simp_rw [e]
  simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const (value h u)).const_add 1).sqrt
    (by simp)).sub_const 1

namespace Source
variable (s : Source)

def jerk (t : ℝ) := deriv (deriv (deriv s.Q)) t

theorem jerk_properties (t : ℝ) (hd : DifferentiableAt ℝ (deriv (deriv s.Q)) t) :
    (s.jerk t)ᵀ = s.jerk t ∧ trace (s.jerk t) = 0 := by
  have h : HasDerivAt (deriv (deriv s.Q)) (s.jerk t) t := hd.hasDerivAt
  have e (u : ℝ) : (deriv (deriv s.Q) u)ᵀ = deriv (deriv s.Q) u := by
    have symm : (s.stress u)ᵀ = s.stress u := by
      ext i j
      simp only [stress,transpose_apply,of_apply]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
        congrArg (fun A : M => A i j) (s.symm u x))
    rw [s.acceleration,TransverseTrace.stf,transpose_sub,transpose_smul,transpose_smul,
      transpose_one,symm]
  have h' : HasDerivAt (fun u => (deriv (deriv s.Q) u)ᵀ) (s.jerk t)ᵀ t :=
    (hasDerivAt_matrix_iff _ _ _).mpr fun i j =>
      (hasDerivAt_matrix_iff _ _ _).mp h j i
  have h'' := hasDerivAt_trace h
  simp_rw [e] at h'
  simp_rw [s.acceleration,TransverseTrace.trace_free] at h''
  exact ⟨h'.unique h,h''.unique (hasDerivAt_const _ _)⟩

variable (G c r : ℝ)

theorem wave_rate (t : ℝ) (x : S) (hd : DifferentiableAt ℝ (deriv (deriv s.Q)) (t-r/c)) :
    deriv (fun u => s.wave G c r u x) t =
      (2*G/(r*c^4)) • TT (ray x) (s.jerk (t-r/c)) := by
  have ht : HasDerivAt (fun u => deriv (deriv s.Q) (u-r/c)) (s.jerk (t-r/c)) t := by
    have dh := hd.hasDerivAt.scomp t ((hasDerivAt_id' t).sub_const (r/c))
    simp only [Function.comp_def,one_smul] at dh
    exact dh
  exact (( (projector x).hasFDerivAt.comp_hasDerivAt t ht).const_smul
    (2*G/(r*c^4))).deriv

/-- Flux per area in the quadratic TT wave energy law, integrated over
a sphere of radius r. A time average will be taken below. -/
def power (t : ℝ) :=
  r^2 * (c^3/(32*π*G)) * ∫ x : S, ∑ i, ∑ j,
    (deriv (fun u => s.wave G c r u x) t i j)^2 ∂σ

theorem radiation (hG : G ≠ 0) (hc : c ≠ 0) (hr : r ≠ 0) (t : ℝ)
    (hd : DifferentiableAt ℝ (deriv (deriv s.Q)) (t-r/c)) :
    s.power G c r t = G/(5*c^5) * ∑ i, ∑ j, (s.jerk (t-r/c) i j)^2 := by
  obtain ⟨hs,ht⟩ := s.jerk_properties _ hd
  let H := s.jerk (t-r/c)
  have e (x : S) : (∑ i, ∑ j, (deriv (fun u => s.wave G c r u x) t i j)^2) =
      (2*G/(r*c^4))^2 * pattern H x := by
    rw [projected H hs ht,s.wave_rate G c r t x hd]
    simp only [Matrix.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum,H]
  have he := angular H hs ht
  change (∫ x, pattern H x ∂σ) / (4*π) = _ at he
  rw [div_eq_iff (by positivity)] at he
  unfold power
  simp_rw [e]
  rw [integral_const_mul, he]
  change _ = G / (5*c^5) * ∑ i, ∑ j, (H i j)^2
  field_simp
  ring

theorem mean_power (hG : G ≠ 0) (hc : c ≠ 0) (hr : r ≠ 0)
    (hd : Differentiable ℝ (deriv (deriv s.Q))) (a b : ℝ) :
    (∫ t in a..b, s.power G c r t)/(b-a) =
      G/(5*c^5) * ((∫ t in a..b, ∑ i, ∑ j, (s.jerk (t-r/c) i j)^2)/(b-a)) := by
  simp_rw [fun t => s.radiation G c r hG hc hr t (hd _)]
  rw [intervalIntegral.integral_const_mul,mul_div_assoc]

end Source
end
end Theory.QuadrupoleSource
