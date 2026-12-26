import Mathlib
import math.Irreducible

/-!
# The ingoing Kerr chart

Use advanced time v, radius r, y = cos θ, and ingoing azimuth φ. All
components below are independent of v and φ. The only denominators are
powers of Σ and 1−y². Neither vanishes at a positive-radius horizon away
from the polar axis. Partial derivatives use real differentiation.
-/
namespace Theory.KerrChart
noncomputable section

inductive Axis where
  | time | radial | polar | az
open Axis

def sum4 (f : Axis → ℝ) := f time + f radial + f polar + f az

def partialAt (i : Axis) (f : ℝ → ℝ → ℝ) (r y : ℝ) : ℝ :=
  match i with
  | radial => deriv (fun t => f t y) r
  | polar => deriv (f r) y
  | _ => 0

def sigma (a r y : ℝ) := r^2 + a^2*y^2
def sine (y : ℝ) := 1-y^2
def disk (a r : ℝ) := r^2+a^2
def delta (M a r : ℝ) := disk a r - 2*M*r
def diff (a r y : ℝ) := r^2 - a^2*y^2

def metric (M a : ℝ) (i j : Axis) (r y : ℝ) : ℝ :=
  match i,j with
  | time,time => 2*M*r/sigma a r y - 1
  | time,radial | radial,time => 1
  | time,az | az,time => -2*M*r*a*sine y/sigma a r y
  | radial,az | az,radial => -a*sine y
  | polar,polar => sigma a r y/sine y
  | az,az => (disk a r + 2*M*r*a^2*sine y/sigma a r y)*sine y
  | _,_ => 0

def inverse (M a : ℝ) (i j : Axis) (r y : ℝ) : ℝ :=
  (match i,j with
  | time,time => a^2*sine y
  | time,radial | radial,time => disk a r
  | time,az | az,time | radial,az | az,radial => a
  | radial,radial => delta M a r
  | polar,polar => sine y
  | az,az => 1/sine y
  | _,_ => 0) / sigma a r y

/-- The upper index comes first. -/
def gamma (M a : ℝ) (i j k : Axis) (r y : ℝ) : ℝ :=
  let P := sigma a r y
  let S := sine y
  let D := disk a r
  let z := M*diff a r y
  let B := r*P^2 - z*a^2*S
  let Δ := delta M a r
  match i,j,k with
  | time,time,time => D*z/P^3
  | time,time,polar | time,polar,time => 2*M*a^2*r*y/P^2
  | time,time,az | time,az,time => -a*S*D*z/P^3
  | time,radial,polar | time,polar,radial => a^2*y/P
  | time,radial,az | time,az,radial => a*r*S/P
  | time,polar,polar => -r*D/(S*P)
  | time,polar,az | time,az,polar => -2*M*a^3*r*y*S/P^2
  | time,az,az => -D*S*B/P^3
  | radial,time,time => Δ*z/P^3
  | radial,time,radial | radial,radial,time => -z/P^2
  | radial,time,az | radial,az,time => -a*S*Δ*z/P^3
  | radial,radial,polar | radial,polar,radial => a^2*y/P
  | radial,radial,az | radial,az,radial => a*S*(z+r*P)/P^2
  | radial,polar,polar => -r*Δ/(S*P)
  | radial,az,az => -1*S*Δ*B/P^3
  | polar,time,time => 2*M*a^2*r*y*S/P^3
  | polar,time,az | polar,az,time => -2*M*a*r*y*D*S/P^3
  | polar,radial,polar | polar,polar,radial => r/P
  | polar,radial,az | polar,az,radial => -a*y*S/P
  | polar,polar,polar => y*D/(S*P)
  | polar,az,az => y*S*(D*P^2 + 2*M*a^2*r*S*(D+P))/P^3
  | az,time,time => a*z/P^3
  | az,time,polar | az,polar,time => 2*M*a*r*y/(S*P^2)
  | az,time,az | az,az,time => -1*a^2*S*z/P^3
  | az,radial,polar | az,polar,radial => a*y/(S*P)
  | az,radial,az | az,az,radial => r/P
  | az,polar,polar => -a*r/(S*P)
  | az,polar,az | az,az,polar => -1*y*(P^2 + 2*M*a^2*r*S)/(S*P^2)
  | az,az,az => -a*S*B/P^3
  | _,_,_ => 0

def trace (a : ℝ) (i : Axis) (r y : ℝ) : ℝ :=
  match i with
  | radial => 2*r/sigma a r y
  | polar => 2*a^2*y/sigma a r y
  | _ => 0

def lower (M a : ℝ) (i j k : Axis) (r y : ℝ) : ℝ :=
  sum4 fun l => metric M a i l r y * gamma M a l j k r y

def ricci (M a : ℝ) (i j : Axis) (r y : ℝ) : ℝ :=
  sum4 (fun k => partialAt k (gamma M a k i j) r y)
  - partialAt j (fun x z => sum4 fun k => gamma M a k i k x z) r y
  + sum4 (fun k => (sum4 fun l => gamma M a l k l r y) * gamma M a k i j r y)
  - sum4 (fun k => sum4 fun l => gamma M a k j l r y * gamma M a l i k r y)

variable {M a r y : ℝ}

theorem symmetric (M a : ℝ) (i j : Axis) : metric M a i j = metric M a j i := by
  cases i <;> cases j <;> rfl

theorem torsion_free (M a : ℝ) (i j k : Axis) : gamma M a i j k = gamma M a i k j := by
  cases i <;> cases j <;> cases k <;> rfl

theorem deriv_m (c t : ℝ) : deriv (HMul.hMul c) t = c := by
  simp
theorem deriv_n (t : ℝ) : deriv (fun x : ℝ => -x) t = -1 := deriv_neg t
theorem polarAt (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialAt polar f x y = deriv (fun t => f x t) y := rfl
theorem radialAt (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialAt radial f x y = deriv (fun t => f t y) x := rfl
theorem timeAt (f : ℝ → ℝ → ℝ) (x y : ℝ) : partialAt time f x y = 0 := rfl
theorem azAt (f : ℝ → ℝ → ℝ) (x y : ℝ) : partialAt az f x y = 0 := rfl

set_option maxHeartbeats 6000000

theorem is_inverse (M : ℝ) (hp : r^2 + a^2*y^2 ≠ 0)
    (hs : 1-y^2 ≠ 0) (i j : Axis) :
    sum4 (fun k => inverse M a i k r y * metric M a k j r y) =
      @ite ℝ (i = j) (Classical.propDecidable _) 1 0 := by
  have hp' : r^2 + y^2*a^2 ≠ 0 := by rw [mul_comm (y^2)]; exact hp
  classical
  cases i <;> cases j <;>
    simp [sum4,inverse,metric,delta,disk,sigma,sine] <;> field_simp <;> ring

theorem contraction (M : ℝ) (hp : r^2 + a^2*y^2 ≠ 0)
    (hs : 1-y^2 ≠ 0) (i : Axis) :
    sum4 (fun k => gamma M a k i k r y) = trace a i r y := by
  cases i <;> simp [sum4,gamma,trace,diff,disk,sigma,sine] <;> field_simp <;> ring

theorem compatible (M : ℝ) (hp : r^2 + a^2*y^2 ≠ 0)
    (hs : 1-y^2 ≠ 0) (i j k : Axis) :
    partialAt i (metric M a j k) r y =
      lower M a j i k r y + lower M a k i j r y := by
  have hp' : r^2 + y^2*a^2 ≠ 0 := by rw [mul_comm (y^2)]; exact hp
  cases i <;> cases j <;> cases k <;>
    simp (disch := first | fun_prop (disch := solve_by_elim [pow_ne_zero,mul_ne_zero]) | solve_by_elim [pow_ne_zero,mul_ne_zero])
      only [polarAt,radialAt,timeAt,azAt, sum4, lower, metric,gamma,delta,disk,diff,sigma,sine,
        deriv_m,deriv_const',deriv_id'',deriv_fun_add,deriv_fun_sub,deriv_fun_mul,deriv_fun_pow,deriv_fun_div,
        zero_mul,mul_zero,mul_one,one_mul,zero_add,add_zero,sub_zero] <;>
      field_simp <;> ring

end
end Theory.KerrChart
