import math.WallStride
import math.WallVisibility

/-!
# An asymptotic upper bound on odd visibility

Make the row arbitrarily long compared with the inverse visibility
fraction, while still fitting it in a fixed multiple of the square
root of time. This removes the endpoint cost even for a fraction
tending to zero.
-/
namespace Theory.WallBessel
noncomputable section
set_option autoImplicit false

open UnsolvedTargets.Infrared Filter Topology WallVisibility

def rows (p : Wall) (U : Box → ℝ) : Prop :=
  ∀ D : ℝ, 0 < D → ∀ᶠ x in late,
    ∀ N w : ℕ, 0 < N → 0 < w → ((N:ℝ)*(2*w))^2 ≤ D*time x →
      ∀ q ∈ p.scores x w, 0 < q →
        Limit (p.total x) ((2*(w:ℝ))^2 * U x) (q - p.total x/N)

def remain (K : ℕ) := 1-1/(K:ℝ)

theorem remain_nonneg {K : ℕ} (p : 0 < K) : 0 ≤ remain K := by
  have w : 1 ≤ (K:ℝ) := by exact_mod_cast p
  exact sub_nonneg.mpr (div_le_self zero_le_one w)

theorem remain_one : Tendsto remain atTop (𝓝 1) := by
  unfold remain
  simpa only [sub_zero] using
    (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))

theorem row_fraction {K N : ℕ} {V q : ℝ} (k : 0 < K) (n : 0 < N) (p : 0 < V)
    (a : 4*V ≤ N*q) : remain K * q ≤ q - V/((K*N:ℕ):ℝ) := by
  unfold remain
  push_cast
  field_simp
  linarith only [p,a]

theorem estimated {K N : ℕ} {C W V q t U : ℝ} (k : 0 < K) (n : 0 < N)
    (c : 0 < C) (w : 0 < W) (v : 0 < V) (b : 0 < t) (z : 0 < q)
    (a : 4*V ≤ N*q) (g : W*V ≤ C*Real.sqrt t*q)
    (e : Limit V (W^2*U) (q - V/((K*N:ℕ):ℝ))) :
    remain K ^ 2 / C^2 * V ≤ t*U := by
  have r := remain_nonneg k
  have m := row_fraction k n v a
  have j := e.square v ((mul_nonneg r z.le).trans m)
  have y : remain K*(W*V) ≤ C*Real.sqrt t*(q-V/((K*N:ℕ):ℝ)) := by
    apply (mul_le_mul_of_nonneg_left g r).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left m (by positivity)
  have i := pow_le_pow_left₀ (by positivity) y 2
  rw [mul_pow (C*Real.sqrt t),mul_pow C,Real.sq_sqrt b.le] at i
  have u := i.trans (mul_le_mul_of_nonneg_left j (by positivity))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < W^2*V)
  linarith only [u]

theorem quantitative {p : Wall} {U : Box → ℝ} {C : ℝ}
    (h : rows p U) (c : 0 < C) {K : ℕ} (k : 0 < K) :
    ∀ᶠ x in late, visible p C x → remain K ^ 2 / C^2 * p.total x ≤ time x * U x := by
  filter_upwards [h ((K:ℝ)^2*(25*C^2)) (by positivity)] with x u
  rintro ⟨v,w,a,b,q,l,g⟩
  have z := positive x
  have m : 0 < 2*(w:ℝ) := by positivity
  have o : 0 < q := pos_of_mul_pos_right ((mul_pos m v).trans_le g) (by positivity)
  obtain ⟨N,n,r,j⟩ := DetectorPacking.choose_copies c z m b v g
  have y : (((K*N:ℕ):ℝ)*(2*w))^2 ≤ (K:ℝ)^2*(25*C^2)*time x := by
    rw [Nat.cast_mul,mul_assoc,mul_pow,mul_assoc ((K:ℝ)^2)]
    exact mul_le_mul_of_nonneg_left j (sq_nonneg _)
  exact estimated k n c m v z o r g (u _ w (mul_pos k n) a y q l o)

end
end Theory.WallBessel
