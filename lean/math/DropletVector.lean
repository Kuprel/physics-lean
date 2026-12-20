import math.HusimiWeighted
import math.DropletInstrument

/-!
# Strong error from polynomial tests

Use a weighted L² moment of the ket to control the error against
arbitrary unit bras. Density then gives a Hilbert norm bound.
-/
namespace Theory.Droplet.Multipole
noncomputable section
set_option autoImplicit false
open MeasureTheory MatrixOscillator Real CompletedFock
open scoped InnerProductSpace

variable {n : ℕ} [NeZero n]

def allowance (l : ℕ) (q : relative n) := √((n:ℝ) * Husimi.cost l (orbital q))

theorem vector_bound (l : ℕ) (q : relative n) (x : ParticleSpace n)
    {w : ℂ → ℂ} {B : ℝ} (hb : 0 ≤ B) (hw : ∀ z, ‖w z‖ ≤ B * ‖z‖^l)
    (e : ∀ p, (π:ℂ) * ⟪particleVector n p,x⟫_ℂ =
        ∫ z, w z * particleSymbol p q z) :
    ‖x‖ ≤ B * allowance l q := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have t (u : ParticleSpace n) : 2*n*(π * ‖⟪u,x⟫_ℂ‖) ≤
      π*n*‖u‖^2 + (n*B)^2 * (π * Husimi.cost l (orbital q)) := by
    refine (particle_dense n).induction_on u (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro p
    have r := Husimi.weighted (orbital p) (orbital q) l hn.le hw
    change 2*(n:ℝ)*‖∫ z, w z * particleSymbol p q z‖ ≤ _ at r
    rw [← e p,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,orbital_embed] at r
    exact r
  have h := t x
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at h
  unfold allowance
  apply le_of_sq_le_sq _ (mul_nonneg hb (sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hn.le (Husimi.cost_nonneg _ _))]
  apply le_of_mul_le_mul_left _ (mul_pos pi_pos hn)
  linarith

end
end Theory.Droplet.Multipole
