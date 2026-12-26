import math.AdSConvergeDerived
import math.DoubleSeriesTameStep

/-!
# The induction on the power of `t` for the formal solution

`AdSSeriesSolution` constructs the formal solution `psi c`, `chi c` of the regular
Einstein–scalar system with the data `Ψ = c`, `χ = 0` at `t = 0`. This file proves that for
`|c| ≤ 1/400000` the three series `psi c`, `∂_y (psi c)` and `chi c` are tame for every cutoff
`M`, with the radius `ρ₀ = 4`, the rate `K = 60000` and the constant `|c|`
(`hyp_all`: the hypothesis `Hyp` of `AdSConvergeDerived` holds for every `M`).

The proof is the induction of the Cauchy–Kovalevskaya theorem. At `M = 0` the coefficients of
`t⁰` are `c`, `0`, `0`. From `M` to `M + 1`, the derivatives in `t` of the three series are the
right-hand sides bounded in `AdSConvergeDerived`, and `Tame.step_of_dt` applies because
`4 · 14592 ≤ 60000`.

Nothing here is about the sums of the series (see `AdSConvergeSolution` for convergence).
-/
namespace Theory.AdSConverge
noncomputable section
set_option autoImplicit false

open Theory.DoubleSeries

/-- The induction hypothesis at the cutoff `0`: the coefficients of `t⁰` are `c`, `0`, `0`. -/
theorem hyp_zero {K : ℝ} (hK : 0 < K) (c : ℝ) :
    Hyp K |c| 0 (AdSSeries.psi c) (AdSSeries.chi c) where
  psi := (tame_const hK (by norm_num) c 0).congr_coeff fun m hm => by
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    rw [AdSSeries.coeff_psi_zero, DoubleSeries.coeff_const, ite_eq_left rfl]
  dpsi := ((tame_zero hK (by norm_num) 0).mono (abs_nonneg c)).congr_coeff fun m hm => by
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    rw [DoubleSeries.coeff_dy, AdSSeries.coeff_psi_zero, PowerSeries.derivative_C, map_zero]
  chi := ((tame_zero hK (by norm_num) 0).mono (abs_nonneg c)).congr_coeff fun m hm => by
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    rw [AdSSeries.coeff_chi_zero, map_zero]

/-- For `|c| ≤ 1/400000` the series `psi c`, `∂_y (psi c)` and `chi c` are tame for every
cutoff, with the radius `4`, the rate `60000` and the constant `|c|`. -/
theorem hyp_all {c : ℝ} (hc : |c| ≤ 1 / 400000) (M : ℕ) :
    Hyp 60000 |c| M (AdSSeries.psi c) (AdSSeries.chi c) := by
  induction M with
  | zero => exact hyp_zero (by norm_num) c
  | succ M ih =>
    have h0 : 0 ≤ |c| := abs_nonneg c
    have h1 : DTame 60000 4 (112 * |c|) M (dt (AdSSeries.psi c)) :=
      dcast (dTame_psiRhs ih hc) rfl (AdSSeries.psi_equation c).symm
    have h2 : DTame 60000 4 (64 * |c|) M (dt (dy (AdSSeries.psi c))) :=
      dcast (dTame_dy_psiRhs ih hc) rfl (AdSSeries.dy_psi_equation c).symm
    have h3 : DTame 60000 4 (14592 * |c|) M (dt (AdSSeries.chi c)) :=
      dcast (dTame_chiRhs ih hc) rfl (AdSSeries.chi_equation c).symm
    exact ⟨ih.psi.step_of_dt h1 (by linarith), ih.dpsi.step_of_dt h2 (by linarith),
      ih.chi.step_of_dt h3 (by linarith)⟩

end
end Theory.AdSConverge
