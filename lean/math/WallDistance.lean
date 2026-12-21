import math.RadialStress

/-!
# How far a translated detector has to move

The length uses the current logarithmic slope X/Y, without replacing
that slope by a positive asymptotic mass. Six-power decay makes
the length at most linear. A positive limiting slope makes it at most
a constant times square root time.
-/
namespace Theory.WallDistance
noncomputable section
set_option autoImplicit false
open Set Filter Topology Real WilsonInvariant WilsonInvariant.Data

variable (A : Data) {t ε : ℝ}

def length (ε t : ℝ) := ⌈√(32*A.Y t/(ε*A.radialQ t))⌉₊

theorem lower (p : 0 < t) (e : 0 < ε) (x : 0 < A.radialQ t) :
    32*A.Y t ≤ (length A ε t:ℝ)^2*(ε*A.radialQ t) := by
  have y := A.pos _ p
  have k := pow_le_pow_left₀ (sqrt_nonneg _) (Nat.le_ceil (√(32*A.Y t/(ε*A.radialQ t)))) 2
  rw [sq_sqrt (by positivity),div_le_iff₀ (by positivity)] at k
  exact k

theorem positive (p : 0 < t) (e : 0 < ε) (x : 0 < A.radialQ t) :
    0 < length A ε t := by
  have y := A.pos _ p
  unfold length
  exact Nat.ceil_pos.mpr (by positivity)

theorem short_sum (p : 0 < t) (e : 0 < ε) (x : 0 < A.radialQ t)
    (h : A.radialQ t ≤ A.Y t - A.response t 1) :
    16*(A.Y t - A.response t (length A ε t)) <
      (length A ε t:ℝ)^2 * (ε*(A.Y t - A.response t 1)) := by
  apply lt_of_lt_of_le _ ((lower A p e x).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h e.le) (sq_nonneg _)))
  linarith only [RadialStress.loss_cap A p (length A ε t),A.pos _ p]

theorem sixth (z : Tendsto A.Y atTop (𝓝 0)) (p : 0 < t) :
    6*A.Y t ≤ t*A.X t := by
  have j : AntitoneOn (fun u => u*A.X u - 6*A.Y u) (Ioi 0) := by
    refine WilsonRadial.decreasing (d := fun u => -(u*A.L u)) ?_
      (fun u q => neg_nonpos.mpr (mul_nonneg q.le (A.subharmonic _ q)))
    intro u q
    convert ((hasDerivAt_id' u).mul (A.dx u q)).sub ((A.dy u q).const_mul 6) using 1 <;> try rfl
    field_simp
    ring
  have h := A.vanishing_x.sub (z.const_mul 6)
  rw [mul_zero,sub_zero] at h
  apply sub_nonneg.mp
  apply le_of_tendsto h
  filter_upwards [eventually_ge_atTop t] with u k using j p (p.trans_le k) k

theorem linear (z : Tendsto A.Y atTop (𝓝 0)) (p : 1 ≤ t) (e : 0 < ε) :
    (length A ε t:ℝ) ≤ (√(16/(3*ε))+1)*t := by
  have q := zero_lt_one.trans_le p
  have a := sixth A z q
  have x : 0 < A.X t := pos_of_mul_pos_right
    (lt_of_lt_of_le (mul_pos (by norm_num) (A.pos _ q)) a) q.le
  have b : 32*A.Y t/(ε*A.radialQ t) ≤ 16/(3*ε)*t^2 := by
    unfold radialQ
    field_simp
    linarith only [a]
  unfold length
  apply (Nat.ceil_lt_add_one (sqrt_nonneg _)).le.trans
  have m := sqrt_le_sqrt b
  rw [sqrt_mul (by positivity),sqrt_sq q.le] at m
  linarith only [m,p]

theorem diffusive (m : 0 < A.rate) (p : 1 ≤ t) (e : 0 < ε) :
    (length A ε t:ℝ) ≤ (√(32/(ε*A.rate))+1)*√t := by
  have q := zero_lt_one.trans_le p
  have a := (le_div_iff₀ (A.pos t q)).mp (A.slope_bound q).1
  have x : 0 < A.X t := (mul_pos m (A.pos t q)).trans_le a
  have b : 32*A.Y t/(ε*A.radialQ t) ≤ 32/(ε*A.rate)*t := by
    unfold radialQ
    field_simp
    linarith only [a]
  unfold length
  apply (Nat.ceil_lt_add_one (sqrt_nonneg _)).le.trans
  have k := sqrt_le_sqrt b
  rw [sqrt_mul (by positivity)] at k
  linarith only [k,one_le_sqrt.mpr p]

theorem necessary (e : 0 < ε) {K : ℝ} (x : ∀ r, 0 < r → 0 < A.radialQ r)
    (h : ∃ᶠ t in atTop, (length A ε t:ℝ)^2 ≤ K*t) :
    32 ≤ K*ε*A.rate := by
  apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds (A.slope_limit.const_mul (K*ε))
  refine (h.and_eventually (eventually_gt_atTop 0)).mono fun t u => ?_
  have g := (lower A u.2 e (x t u.2)).trans
    (mul_le_mul_of_nonneg_right u.1 (mul_nonneg e.le (x t u.2).le))
  rw [radialQ] at g
  have a := A.pos t u.2
  have v := u.2
  rw [← mul_div_assoc,le_div_iff₀ a]
  field_simp at g
  linarith only [g]

end
end Theory.WallDistance
