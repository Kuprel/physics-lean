import math.EventLaunchSequences

/-!
# Sensitivity to errors in the two logarithmic costs

A base cost error of second order and a shifted cost error of
first order can both bias the recovered tide. Here the orders
refer to the observed signed displacement of the ideal probe.
-/
namespace Theory.EventGeometry.Crossing
noncomputable section
open Real Set Filter Topology

open JacobiEvolution Relational

def baseError (p q : Pair) := (cost q.1 - cost p.1) / dial p ^ 2
def shiftError (p q : Pair) := (cost q.2 - cost p.2) / dial p

variable {m : ℕ} [NeZero m] {F : Tidal m} {i : Fin m} {p q : Stream} {a b : ℝ}

theorem gain (h : Forward p F i)
    (x : Tendsto (fun n => baseError (p n) (q n)) atTop (𝓝 a))
    (y : Tendsto (fun n => shiftError (p n) (q n)) atTop (𝓝 b)) :
    Tendsto (fun n => dial (q n) / dial (p n)) atTop (𝓝 (1+b/2)) := by
  have t := (((y.sub (x.mul h.small)).div_const 2).const_add 1)
  rw [mul_zero,sub_zero] at t
  apply t.congr
  intro n
  have k := (h.positive n).ne'
  change 1+(shiftError (p n) (q n)-baseError (p n) (q n)*dial (p n))/2 = _
  rw [shiftError,baseError]
  field_simp
  rw [dial,dial,Spherical.Normal.response,Spherical.Normal.response]
  ring

theorem bias (h : Forward p F i)
    (x : Tendsto (fun n => baseError (p n) (q n)) atTop (𝓝 a))
    (y : Tendsto (fun n => shiftError (p n) (q n)) atTop (𝓝 b))
    (z : 1+b/2 ≠ 0) :
    Tendsto (fun n => estimate (q n)) atTop
      (𝓝 (1 + (F.K 0 i i - 1 - a)/(1+b/2)^2)) := by
  have c := gain h x y
  have t := ((((h.limit.sub_const 1).sub x).div (c.pow 2) (pow_ne_zero 2 z)).const_add 1)
  apply t.congr'
  filter_upwards [c.eventually_ne z] with n v
  have k := (h.positive n).ne'
  have l : dial (q n) ≠ 0 := fun e => v (by rw [e,zero_div])
  change (1+(1+(1-cost (p n).1)/dial (p n)^2 - 1 - baseError (p n) (q n))/
    (dial (q n)/dial (p n))^2) = 1+(1-cost (q n).1)/dial (q n)^2
  rw [baseError]
  field_simp
  ring

theorem consistent (h : Forward p F i)
    (x : Tendsto (fun n => baseError (p n) (q n)) atTop (𝓝 0))
    (y : Tendsto (fun n => shiftError (p n) (q n)) atTop (𝓝 0)) :
    read q = F.K 0 i i := by
  have t := bias h x y (by norm_num)
  rw [zero_div,add_zero,one_pow,div_one,sub_zero,add_comm 1,sub_add_cancel] at t
  exact t.limUnder_eq

end
end Theory.EventGeometry.Crossing
