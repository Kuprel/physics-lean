import math.BMNFourMatch

/-!
# The undressed rational four-letter level by a polynomial identity
-/
namespace Theory.PlaneWave.FourLoop
noncomputable section
set_option autoImplicit false

open Real Filter Topology
variable {g x : ℝ}

def reduce1 (t p : ℝ) :=
  -48-7*(p-12)+(p-12)^2/2+(p-12)^3/16+t*p^3*(p-12)/32+t^2*p^5/256

def reduce2 (t p : ℝ) :=
  let u := reduce1 t p
  (-7)*u+t*u^2/2+t^2*u^3/16+t*p^3*u/32+t*p^5/256

def reduce3 (t p : ℝ) :=
  let u := reduce1 t p
  (-7)*reduce2 t p+u^2/2+t*u^3/16+p^3*u/32+p^5/256

theorem four_relation (hg : 0 < g) (s : Bethe.Solution 2 1 g 0 x) :
    let t := factor 2*g
    let p := slope 2 g x
    p-12 = t*reduce1 t p := by
  have e := endpoint (by decide : 0 < 2) hg s
  dsimp only [weight,edgeSize] at e ⊢
  have k : mismatch 2 x = eigen x*(eigen x-12)/8 := by
    norm_num only [mismatch,Nat.cast_ofNat,show (2:ℝ)+1 = 3 by norm_num,sin_three_mul,eigen]
    ring
  have m : cos ((↑(2:ℕ):ℝ)*x) = 1-eigen x/8 := by
    rw [Nat.cast_ofNat,cos_two_mul_eq_one_sub,eigen]
    ring
  rw [k,m,← dispersion (by decide : 0 < 2) hg] at e
  have a : 0 < bulkRate (factor 2*g) (slope 2 g x) := by
    rw [dispersion (by decide) hg,eigen]
    exact mul_pos (by norm_num) (sq_pos_of_pos s.sin_pos)
  apply mul_left_cancel₀ a.ne'
  unfold reduce1 bulkRate
  unfold bulkRate at e
  linear_combination 8*e

theorem reduce_eq {t p : ℝ} (e : p-12=t*reduce1 t p) :
    t*p-ThreeLoop.energy4 t = t^4*reduce3 t p := by
  have r : reduce1 t p + 48 = t*reduce2 t p := by
    conv_lhs => unfold reduce1
    rw [e]
    unfold reduce2
    ring
  have u : reduce2 t p - 336 = t*reduce3 t p := by
    unfold reduce3
    conv_lhs => unfold reduce2
    linear_combination -7*r
  unfold ThreeLoop.energy4
  linear_combination t*e + t^2*r + t^3*u

theorem rational_short :
    Tendsto (fun g => ((Bethe.level 2 1 g 0-2)-ThreeLoop.energy4 (factor 2*g))/(factor 2*g)^4)
      (𝓝[>] 0) (𝓝 (-2820)) := by
  have p := slope_limit (by decide : 0 < 1) (by decide : 2*1 ≤ 2)
  have e : eigen (angle 2 1) = 12 := by
    rw [eigen,show angle 2 1 = π/3 by norm_num [angle],sq_sin_pi_div_three]
    norm_num
  rw [e] at p
  have u : Continuous (fun z : ℝ × ℝ => reduce3 z.1 z.2) := by
    unfold reduce3 reduce2 reduce1
    fun_prop
  have m := (u.tendsto (0,12)).comp ((to_zero 2).prodMk_nhds p)
  rw [show reduce3 0 12 = -2820 by norm_num [reduce3,reduce2,reduce1]] at m
  apply m.congr'
  filter_upwards [self_mem_nhdsWithin] with g hg
  change 0 < g at hg
  have s : Bethe.Solution 2 1 g 0 (Bethe.branchRoot 2 1 0 g) :=
    Bethe.root_solves (by decide) (by decide) hg.le (Set.left_mem_Icc.mpr zero_le_one)
  have a := reduce_eq (four_relation hg s)
  rw [scaled (by decide) hg] at a
  rw [eq_div_iff (pow_ne_zero 4 (mul_pos (factor_pos (by decide : 0 < 2)) hg).ne'),mul_comm]
  exact a.symm

end
end Theory.PlaneWave.FourLoop
