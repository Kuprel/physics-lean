import math.BMNBESMoments
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The first odd Fourier coefficient and an explicit weak-coupling remainder
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set
variable {j : ℕ} {h : ℝ}

theorem zeta_identity {p : ℕ} (hp : 1 < p) :
    (zetaSum p : ℂ) = riemannZeta p := by
  have a : 1 < (p:ℂ).re := by simpa using hp
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow a,zetaSum,Complex.ofReal_tsum]
  simp only [weight,Complex.cpow_natCast,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_natCast]

def weakConstant := 128/3*zetaSum 3
def nextConstant := 2048/5*zetaSum 5

theorem weakConstant_pos : 0 < weakConstant := by
  have := zeta_pos (show 1 < 3 by decide)
  unfold weakConstant
  positivity

theorem weak_bound (hj : 0 < j) (l : ℕ) (h : ℝ) :
    |coeff h j l| ≤ weakConstant*|h|^3 := by
  rw [coeff_kernel hj]
  apply moment_bound
  intro z hz
  apply (kernel_bound _).trans
  have z0 := hz.1
  rw [abs_mul,abs_of_nonneg hz.1]
  have a := zeta_pos (show 1 < 3 by decide)
  calc
    _ ≤ 2*((|h| * 4)^3/3)*zetaSum 3 := by gcongr; exact hz.2
    _ = _ := by unfold weakConstant; ring

theorem weak_first (hh : 0 ≤ h) :
    |coeff h 1 0-2*zetaSum 3*h^3| ≤ nextConstant*h^5 := by
  let q := (2/3)*zetaSum 3*h^3
  have k : Continuous (fun z => kernel (h*z)) :=
    kernel_cont.comp (continuous_const.mul continuous_id)
  have v : coeff h 1 0-2*zetaSum 3*h^3 =
      moment 1 0 (fun z => kernel (h*z) + q*z^3) := by
    rw [coeff_kernel (by decide),moment_add _ _ k (by fun_prop),
      moment_mul _ _ q (fun z => z^3),moment_cube]
    unfold q
    ring
  rw [v]
  apply moment_bound
  intro z hz
  have a := zeta_pos (show 1 < 5 by decide)
  have u := hz.1
  rw [show q*z^3 = (2/3)*zetaSum 3*(h*z)^3 by unfold q; ring]
  calc
    _ ≤ _ := kernel_weak (mul_nonneg hh u)
    _ ≤ (2/5)*zetaSum 5*(h*4)^5 := by gcongr; exact hz.2
    _ = _ := by unfold nextConstant; ring

theorem weak_limit : Tendsto (fun h => coeff h 1 0/h^3) (𝓝[>] 0) (𝓝 (2*zetaSum 3)) := by
  have l : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have u : Tendsto (fun h => nextConstant*h^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (l.pow 2).const_mul nextConstant
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [Real.norm_eq_abs,div_sub' (by positivity : t^3 ≠ 0),mul_comm (t^3) (2*zetaSum 3),abs_div,
    abs_of_pos (by positivity : 0 < t^3),div_le_iff₀ (by positivity)]
  exact (weak_first ht.le).trans_eq (by ring)

end
end Theory.PlaneWave.BES
