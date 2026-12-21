import math.SlabDistances
import math.SlabViolation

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

def scale (k : ℕ) (m : ℝ) := 4*(k:ℝ)^2*m

theorem choose_scale {m : ℝ} (p : 0 < m) (K : ℕ) : ∃ k, K ≤ k ∧ start ≤ scale k m := by
  obtain ⟨j,q⟩ := exists_nat_gt (start / m)
  let k := max j K
  have h : (j:ℝ) ≤ k := by exact_mod_cast le_max_left j K
  have w : (k:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) k)
  refine ⟨k,le_max_right _ _,(div_le_iff₀ p).mp ?_⟩
  linarith only [h,w,q,sq_nonneg (k:ℝ)]

variable {X : Type*} {l : Filter X} {T Y V : X → ℝ} {m : ℝ}
  {u : X → ℕ → ℝ} (h : Tendsto T l atTop)

include h in
theorem samples_limit
    (r : ∀ {S : X → ℕ} {d : ℝ}, Tendsto (fun x => (S x:ℝ)^2/T x) l (𝓝 d) →
      Tendsto (fun x => u x (S x)/Y x) l (𝓝 (1-shape (m*d))))
    {k : ℕ} (p : 0 < k) (j : ℕ) :
    Tendsto (fun x => measured (spanAt k (T x)) (u x) j/Y x) l (𝓝 (profile (scale k m) j)) := by
  obtain ⟨a,b,c⟩ := distances h k p j
  have e := ((r a).add (r c)).sub ((r b).const_mul 2)
  have w (d : ℝ) : m*(d^2*(4*(k:ℝ)^2)) = d^2*scale k m := by unfold scale; ring
  simp only [w] at e
  convert e using 2
  · unfold measured
    ring
  unfold profile sample
  ring

include h in
theorem signal_limit (t : ∀ x, 0 < T x)
    (v : Tendsto (fun x => T x*V x/Y x) l (𝓝 (7/6*m))) (k : ℕ) :
    Tendsto (fun x => ((spanAt k (T x)+1:ℕ):ℝ)^2*(2*V x)/Y x)
      l (𝓝 (7/3*scale k m)) := by
  have e := ((count_limit h k).mul v).const_mul 2
  rw [show 2*(4*(k:ℝ)^2*(7/6*m)) = 7/3*scale k m by unfold scale; ring] at e
  apply e.congr
  intro x
  have q := t x
  field_simp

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
