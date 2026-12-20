import math.FluxPotential
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Charge eigenstates on the physical position disk

Choose the holomorphic polarization, with the central state at charge N.
The generator of the lifted rotations is N - z ∂z. Analytic continuation
from an ordinary point gives uniqueness on the entire disk. Regularity
at the center excludes charges above N. We study nonnegative charges.
-/
namespace Theory.Droplet.Flux.Position
noncomputable section
set_option autoImplicit false
open Set Metric Filter Topology

def generator (N : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ := N*f z - z*deriv f z

def Eigen (N k : ℕ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (domain N) ∧ ∀ z ∈ domain N, generator N f z = k * f z

def wave (N k : ℕ) (z : ℂ) : ℂ := z^(N-k)

variable {N k : ℕ} {f : ℂ → ℂ}

theorem ordinary (hn : 0 < N) : ∃ z ∈ domain N, z ≠ (0:ℂ) := by
  have h := cutoff_pos hn
  let z : ℂ := ↑(cutoff N / 2)
  have e : ‖z‖ = cutoff N / 2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine ⟨z,?_,norm_pos_iff.mp (e.symm ▸ (by positivity : 0 < cutoff N / 2))⟩
  rw [domain,mem_ball,dist_zero_right,e]
  linarith

theorem euler_pow (m : ℕ) (z : ℂ) :
    z * ((m:ℂ)*z^(m-1)) = m*z^m := by
  cases m with
  | zero => simp
  | succ m => rw [Nat.succ_sub_one,pow_succ]; ring

theorem wave_eigen (hk : k ≤ N) : Eigen N k (wave N k) := by
  unfold wave
  refine ⟨by fun_prop,fun z _ => ?_⟩
  rw [generator,(hasDerivAt_pow _ _).deriv,euler_pow,Nat.cast_sub hk]
  ring

theorem Eigen.spectral (hf : Eigen N k f) {z : ℂ} (hz : z ∈ domain N) :
    z*deriv f z = ((N:ℂ)-k)*f z := by
  have e := hf.2 z hz
  unfold generator at e
  linear_combination -e

theorem Eigen.unique (hf : Eigen N k f) (hn : 0 < N) (hk : k ≤ N) :
    ∃ c : ℂ, EqOn f (fun z => c * wave N k z) (domain N) := by
  obtain ⟨w,hw,hw'⟩ := ordinary hn
  let m := N-k
  let g := fun z => f z / z^m
  have s : domain N ∩ {z | z ≠ (0:ℂ)} ∈ 𝓝 w :=
    inter_mem (isOpen_ball.mem_nhds hw) (eventually_ne_nhds hw')
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp s
  have d (z : ℂ) (hz : z ∈ ball w ε) : HasDerivAt g 0 z := by
    obtain ⟨hp,hz'⟩ := hb hz
    have a := (hf.1.differentiableAt (isOpen_ball.mem_nhds hp)).hasDerivAt
    have e : deriv f z * z^m - f z * (m * z^(m-1)) = 0 := by
      apply mul_left_cancel₀ (show z ≠ 0 from hz')
      rw [mul_sub,← mul_assoc,hf.spectral hp,mul_left_comm z (f z),euler_pow,
        show (m:ℂ) = N-k from Nat.cast_sub hk]
      ring
    simpa only [e,zero_div] using! a.fun_div (hasDerivAt_pow m z) (pow_ne_zero m hz')
  refine ⟨g w,(hf.1.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (DifferentiableOn.analyticOnNhd (by unfold wave; fun_prop) isOpen_ball)
    isPreconnected_ball hw ?_⟩
  filter_upwards [ball_mem_nhds w hε] with z hz
  exact (div_eq_iff (pow_ne_zero m (hb hz).2)).mp
    (isOpen_ball.is_const_of_deriv_eq_zero isPreconnected_ball
      (fun u hu => (d u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (d u hu).deriv) hz (mem_ball_self hε))

theorem Eigen.above (hf : Eigen N k f) (hn : 0 < N) (hk : N < k) :
    EqOn f 0 (domain N) := by
  let m := k-N
  have hm : m ≠ 0 := (Nat.sub_pos_of_lt hk).ne'
  have ho : (0:ℂ) ∈ domain N := mem_ball_self (cutoff_pos hn)
  have h0 : f 0 = 0 := by
    have e := hf.spectral ho
    rw [zero_mul] at e
    exact (mul_eq_zero.mp e.symm).resolve_left
      (sub_ne_zero.mpr (Nat.cast_injective.ne hk.ne))
  let g := fun z => f z * z^m
  have d (z : ℂ) (hz : z ∈ domain N) : HasDerivAt g 0 z := by
    have a := (hf.1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have e : deriv f z * z^m + f z * (m * z^(m-1)) = 0 := by
      by_cases h : z = 0
      · simp [h,h0,zero_pow hm]
      apply mul_left_cancel₀ h
      rw [mul_add,← mul_assoc,hf.spectral hz,mul_left_comm z (f z),euler_pow,
        show (m:ℂ) = k-N from Nat.cast_sub hk.le]
      ring
    simpa only [e] using! a.fun_mul (hasDerivAt_pow m z)
  intro z hz
  by_cases h : z = 0
  · exact h ▸ h0
  have e : g z = g 0 := isOpen_ball.is_const_of_deriv_eq_zero isPreconnected_ball
    (fun u hu => (d u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (d u hu).deriv) hz ho
  simp only [g,h0,zero_mul] at e
  exact (mul_eq_zero.mp e).resolve_right (pow_ne_zero m h)

end
end Theory.Droplet.Flux.Position
