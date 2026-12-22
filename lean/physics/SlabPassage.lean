import math.SlabPassage
import physics.SlabViolation

/-!
# Passing the measured profile to the diffusion limit

The integer rounding and the one-step offset disappear at fixed
difference order. The response scale and the order are chosen before
sending time to infinity.
-/
namespace Theory.SlabDifference
noncomputable section
set_option autoImplicit false

open Filter Topology WilsonInvariant.Data

theorem choose_scale {m : ℝ} (p : 0 < m) (K : ℕ) : ∃ k, K ≤ k ∧ start ≤ scale k m := by
  obtain ⟨j,q⟩ := exists_nat_gt (start / m)
  let k := max j K
  have h : (j:ℝ) ≤ k := by exact_mod_cast le_max_left j K
  have w : (k:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) k)
  refine ⟨k,le_max_right _ _,(div_le_iff₀ p).mp ?_⟩
  linarith only [h,w,q,sq_nonneg (k:ℝ)]

variable {X : Type*} {l : Filter X} {T Y V : X → ℝ} {m : ℝ}
  {u : X → ℕ → ℝ} (h : Tendsto T l atTop)

theorem strict_excess {z : ℝ} (p : start ≤ z) {V : X → ℝ}
    (y : ∀ x, 0 < Y x)
    (f : ∀ j, Tendsto (fun x => u x j/Y x) l (𝓝 (profile z j)))
    (s : Tendsto (fun x => V x/Y x) l (𝓝 (7/3*z))) :
    ∀ᶠ x in l, 25*V x < diff (2*order z) (u x) 0 := by
  have a := SlabDifference.limit (v:=fun x j => u x j/Y x) f (2*order z) 0
  have e : 25*(7/3*z) < diff (2*order z) (profile z) 0 :=
    lt_trans (by linarith only [start_floor.trans p]) (violation p)
  filter_upwards [(s.const_mul 25).eventually_lt a e] with x q
  rwa [quotient,← mul_div_assoc,div_lt_div_iff_of_pos_right (y x)] at q

end
end Theory.SlabDifference
