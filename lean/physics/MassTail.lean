import math.MassTail
import physics.MassProbe

/-!
# Identification from a tail of the time lattice

Noisy asymptotics are not substituted for exact equality. If every
sample after some index on one arithmetic time lattice agrees, the
two positive mixtures have identical quadratic mass moments.
-/
namespace Theory.MassUV
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Real Topology

theorem common_moments {μ ν : Measure ℝ} {F G : ℝ → ℝ} (r : Law F μ) (s : Law G ν)
    {t : ℝ} (p : 0 < t)
    (h : ∀ᶠ n : ℕ in atTop, F ((n+1:ℝ)*t) = G ((n+1:ℝ)*t))
    {c : ℝ} (b : 0 < c) : quadraticMoment μ t c = quadraticMoment ν t c := by
  have q : ∀ᶠ n : ℕ in atTop, averaged μ t (fun x => x^n) = averaged ν t (fun x => x^n) := by
    filter_upwards [h] with n e
    rw [r.moment p,s.moment p,e]
  have v := tail_probe (r.positive p) (s.positive p) q b
  rw [r.average_test p b,s.average_test p b] at v
  exact mul_left_cancel₀ (div_pos area_pos (pow_pos p 2)).ne' v

end
end Theory.MassUV
