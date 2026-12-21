import math.PlanarRates

/-!
# Multiplication of all-orders rank expansions

No convergence of the infinite coefficient series is assumed.
Removing the leading term commutes with products by a two-term
identity, so induction on the requested order suffices.
-/
namespace Theory.PlanarRates
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.Infrared Filter Topology

variable {f g c d : Series}

def err (f c : Series) (h N : ℕ) : ℝ :=
  (N:ℝ)^(2*h) * (f N - ∑ j ∈ Finset.range (h+1), c j / (N:ℝ)^(2*j))

def conv (c d : Series) (h : ℕ) := ∑ i ∈ Finset.range (h+1), c i * d (h-i)

def times (r : ℝ) (c : Series) := fun j => r * c j

theorem err_add (f g c d : Series) (h N : ℕ) :
    err (f+g) (c+d) h N = err f c h N + err g d h N := by
  simp only [err,Pi.add_apply,add_div,Finset.sum_add_distrib]
  ring

theorem add (a : evenExpansion f c) (b : evenExpansion g d) :
    evenExpansion (f+g) (c+d) := by
  intro h
  have e : Tendsto (fun N => err f c h N + err g d h N) atTop (𝓝 (0+0:ℝ)) :=
    (a h).add (b h)
  rw [add_zero] at e
  exact e.congr (fun N => (err_add _ _ _ _ h N).symm)

theorem scalar (a : evenExpansion f c) (r : ℝ) :
    evenExpansion (times r f) (times r c) := by
  intro h
  have e := (a h).const_mul r
  rw [mul_zero] at e
  apply e.congr
  intro N
  simp only [times,mul_div_assoc,← Finset.mul_sum]
  ring

theorem split_conv (c d : Series) :
    shift 1 (conv c d) = conv (shift 1 c) d + times (c 0) (shift 1 d) := by
  funext h
  rw [shift,Nat.add_comm 1,conv,Finset.sum_range_succ',Pi.add_apply,conv,times,
    shift,Nat.add_comm 1 h,Nat.sub_zero]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by simp [shift,Nat.add_comm 1])

theorem split_mul (f g : Series) (a b : ℝ) :
    next (f*g) (a*b) = next f a * g + times a (next g b) := by
  funext j
  simp only [next,Pi.mul_apply,Pi.add_apply,times]
  ring

theorem product_order (a : evenExpansion f c) (b : evenExpansion g d) (h : ℕ) :
    Tendsto (err (f*g) (conv c d) h) atTop (𝓝 0) := by
  induction h generalizing f c with
  | zero =>
    have e := ((leading a).mul (leading b)).sub_const (c 0*d 0)
    change Tendsto (fun N => err (f*g) (conv c d) 0 N) atTop (𝓝 0)
    simpa [err,conv] using e
  | succ h ih =>
    have v := ih (recurse.mp a).2
    have w := scalar (recurse.mp b).2 (c 0)
    have p := v.add (w h)
    rw [add_zero] at p
    refine p.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N n
    have t : conv c d 0 = c 0 * d 0 := by simp [conv]
    have m : err (f*g) (conv c d) (h+1) N =
        err (next (f*g) (conv c d 0)) (shift 1 (conv c d)) h N := remove n _ _ h
    rw [m,t,split_mul,split_conv,err_add]
    rfl

theorem mul (a : evenExpansion f c) (b : evenExpansion g d) :
    evenExpansion (f*g) (conv c d) := product_order a b

end
end Theory.PlanarRates
