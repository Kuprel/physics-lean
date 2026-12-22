import math.BMNBESMoments
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The first odd Fourier coefficient and an explicit weak-coupling remainder
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set

theorem zeta_identity {p : ℕ} (hp : 1 < p) :
    (zetaSum p : ℂ) = riemannZeta p := by
  have a : 1 < (p:ℂ).re := by simpa using hp
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow a,zetaSum,Complex.ofReal_tsum]
  simp only [weight,Complex.cpow_natCast,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_natCast]

end
end Theory.PlaneWave.BES
