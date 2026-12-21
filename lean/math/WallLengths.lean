import math.WallSignal

/-!
# Spatial length in units of the diffusion scale

Round up to an even number of physical lattice units. This leaves
a centred slab available without requiring a half-site reflection.
Lengths depend only on the physical time.
-/
namespace Theory.WallGradient
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set

def Length (t : ℕ → ℝ) (m : ℝ) (d : ℕ → ℕ) (s : ℝ) :=
  Tendsto (fun n => (d n:ℝ)/√(t n)) atTop (𝓝 (s/√m))

def steps (t : ℕ → ℝ) (m s : ℝ) (n : ℕ) := ⌈s/√m/2 * √(t n)⌉₊
def walk (t : ℕ → ℝ) (m s : ℝ) (n : ℕ) := 2 * steps t m s n

variable {t : ℕ → ℝ} {m s h : ℝ} {d k : ℕ → ℕ}

theorem covers (t : ℕ → ℝ) (m s : ℝ) (n : ℕ) :
    s/√m * √(t n) ≤ (walk t m s n:ℝ) := by
  unfold walk steps
  push_cast
  linarith only [Nat.le_ceil (s/√m/2 * √(t n))]

theorem walk_length (u : Tendsto t atTop atTop) (q : 0 ≤ s) :
    Length t m (walk t m s) s := by
  have e := ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop
    (tendsto_sqrt_atTop.comp u)).const_add (s/√m)
  rw [add_zero] at e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e ?_ ?_
  · filter_upwards [u.eventually (eventually_gt_atTop 0)] with n b
    exact (le_div_iff₀ (sqrt_pos.mpr b)).mpr (covers t m s n)
  filter_upwards [u.eventually (eventually_gt_atTop 0)] with n b
  have f : 0 ≤ s/√m/2 * √(t n) := by positivity
  apply (div_le_iff₀ (sqrt_pos.mpr b)).mpr
  simp only [Function.comp_apply,add_mul,div_mul_cancel₀ _ (sqrt_pos.mpr b).ne',walk,steps]
  push_cast
  linarith only [Nat.ceil_lt_add_one f]

theorem Length.square (a : Length t m d s) (p : 0 < m) (b : ∀ n, 0 < t n) :
    Tendsto (fun n => (d n:ℝ)^2/t n) atTop (𝓝 (s^2/m)) := by
  have v := Tendsto.pow a 2
  rw [div_pow,sq_sqrt p.le] at v
  exact v.congr fun n => by rw [div_pow,sq_sqrt (b n).le]

theorem Length.lt (a : Length t m d s) (b : Length t m k h) (p : 0 < m)
    (u : ∀ n, 0 < t n) (w : h < s) : ∀ᶠ n in atTop, k n < d n := by
  filter_upwards [Tendsto.eventually_lt b a (div_lt_div_of_pos_right w (sqrt_pos.mpr p))]
    with n e
  exact_mod_cast (div_lt_div_iff_of_pos_right (sqrt_pos.mpr (u n))).mp e

theorem Length.sum (a : Length t m d s) (b : Length t m k h) :
    Length t m (fun n => d n+k n) (s+h) := by
  have v := Tendsto.add a b
  rw [← add_div] at v
  exact v.congr fun _ => by rw [Nat.cast_add,add_div]

theorem Length.diff (a : Length t m d s) (b : Length t m k h) (p : 0 < m)
    (u : ∀ n, 0 < t n) (w : h < s) : Length t m (fun n => d n-k n) (s-h) := by
  have v := Tendsto.sub a b
  rw [← sub_div] at v
  refine v.congr' ?_
  filter_upwards [a.lt b p u w] with n e
  rw [Nat.cast_sub e.le,sub_div]

theorem Length.pos (a : Length t m d s) (p : 0 < m) (b : ∀ n, 0 < t n) (q : 0 < s) :
    ∀ᶠ n in atTop, 0 < d n :=
  a.lt (k:=fun _ => 0) (by simp [Length]) p b q

end
end Theory.WallGradient
