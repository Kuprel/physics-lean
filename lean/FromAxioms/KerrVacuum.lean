import FromAxioms.KerrChart

/-!
# Vacuum in ingoing Kerr coordinates

First contract the connection on a neighborhood, so its trace can be
differentiated. Then compute the Ricci tensor, including the quadratic
terms, without dividing by the horizon polynomial Δ.
-/
namespace FromAxioms.KerrVacuum
open KerrChart KerrChart.Axis Filter Topology
noncomputable section
variable {M a r y : ℝ}

def reduced (M a : ℝ) (i j : Axis) (r y : ℝ) : ℝ :=
  sum4 (fun k => partialAt k (gamma M a k i j) r y)
  - partialAt j (trace a i) r y
  + sum4 (fun k => trace a k r y * gamma M a k i j r y)
  - sum4 (fun k => sum4 fun l => gamma M a k j l r y * gamma M a l i k r y)

theorem reduce (M : ℝ) (hp : r^2 + a^2*y^2 ≠ 0)
    (hs : 1-y^2 ≠ 0) (i j : Axis) :
    ricci M a i j r y = reduced M a i j r y := by
  have d : partialAt j (fun x z => sum4 fun k => gamma M a k i k x z) r y =
      partialAt j (trace a i) r y := by
    cases j with
    | time | az => rfl
    | radial =>
      rw [radialAt,radialAt]
      apply EventuallyEq.deriv_eq
      filter_upwards [ContinuousAt.eventually_ne (g := fun x : ℝ => x^2 + a^2*y^2)
        (x := r) (by fun_prop) hp] with x h
      exact contraction M h hs i
    | polar =>
      rw [polarAt,polarAt]
      apply EventuallyEq.deriv_eq
      filter_upwards [ContinuousAt.eventually_ne (g := fun z : ℝ => r^2 + a^2*z^2)
        (x := y) (by fun_prop) hp, ContinuousAt.eventually_ne
          (g := fun z : ℝ => 1-z^2) (x := y) (by fun_prop) hs] with z h k
      exact contraction M h k i
  simp only [ricci,reduced,d,contraction M hp hs]

private theorem minus (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y => -f y) x = -deriv f x := deriv.neg

set_option maxHeartbeats 20000000 in
theorem vacuum (M : ℝ) (hp : r^2 + a^2*y^2 ≠ 0)
    (hs : 1-y^2 ≠ 0) (i j : Axis) :
    ricci M a i j r y = 0 := by
  rw [reduce M hp hs]
  unfold reduced
  have hp' : r^2 + y^2*a^2 ≠ 0 := by rw [mul_comm (y^2)]; exact hp
  cases i <;> cases j <;>
    simp (disch := first | fun_prop (disch := solve_by_elim [pow_ne_zero,mul_ne_zero]) | solve_by_elim [pow_ne_zero,mul_ne_zero])
      only [polarAt,radialAt,timeAt,azAt, sum4, gamma,trace,delta,disk,diff,sigma,sine,
        deriv_m,deriv_n,minus,deriv_const',deriv_id'',deriv_fun_add,deriv_fun_sub,deriv_fun_mul,deriv_fun_pow,deriv_fun_div,
        zero_mul,mul_zero,mul_one,one_mul,zero_add,add_zero,sub_zero] <;>
      field_simp <;> ring

end
end FromAxioms.KerrVacuum
