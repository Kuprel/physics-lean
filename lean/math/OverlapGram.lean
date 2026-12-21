import math.OverlapSpectral

/-!
# Gram inequalities for three Petz readings

The end moments are both one. The two middle vectors can be
projected away from the first vector before applying Cauchy--Schwarz.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {f u v a b d e w t : ℝ}

structure Allowed (f u v : ℝ) : Prop where
  f_nn : 0 ≤ f
  f_le : f ≤ 1
  u_nn : 0 ≤ u
  v_nn : 0 ≤ v
  square : u^2 ≤ f
  middle : f^2 ≤ u*v
  gram : (v-u*f)^2 ≤ (f-u^2)*(1-f^2)

theorem weighted_cs (W x y : ι → ℝ) (p : ∀ i, 0 ≤ W i) :
    (∑ i, W i * (x i * y i))^2 ≤
      (∑ i, W i * (x i)^2)*(∑ i, W i * (y i)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => √(W i) * x i)
    (fun i => √(W i) * y i)
  simpa only [mul_pow,fun i => mul_mul_mul_comm (√(W i)) (x i) (√(W i)) (y i),
    ← sq,fun i => Real.sq_sqrt (p i)] using h

theorem gram_test (W X Y Z : ι → ℝ) (p : ∀ i, 0 ≤ W i)
    (a : ∑ i, W i*X i^2 = 1) (b : ∑ i, W i*Y i^2 = f)
    (c : ∑ i, W i*Z i^2 = 1) (d : ∑ i, W i*(X i*Y i) = u)
    (e : ∑ i, W i*(X i*Z i) = f) (k : ∑ i, W i*(Y i*Z i) = v) :
    (v-u*f)^2 ≤ (f-u^2)*(1-f^2) := by
  have cross : ∑ i, W i*((Y i-u*X i)*(Z i-f*X i)) = v-u*f := by
    calc
      _ = ∑ i, (W i*(Y i*Z i)-u*(W i*(X i*Z i))-f*(W i*(X i*Y i))
          +u*f*(W i*X i^2)) := sum_congr rfl fun i _ => by ring
      _ = _ := by rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,
        ← mul_sum,← mul_sum,a,d,e,k]; ring
  have residual (T : ι → ℝ) (r y : ℝ) (h : ∑ i, W i*(X i*T i) = r)
      (l : ∑ i, W i*T i^2 = y) : ∑ i, W i*(T i-r*X i)^2 = y-r^2 := by
    calc
      _ = ∑ i, (W i*T i^2-2*r*(W i*(X i*T i))+r^2*(W i*X i^2)) :=
        sum_congr rfl fun i _ => by ring
      _ = _ := by rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,l,h,a]; ring
  have m := weighted_cs W (fun i => Y i-u*X i) (fun i => Z i-f*X i) p
  rwa [cross,residual Y u f d b,residual Z f 1 e c] at m

theorem gram_allowed (W A B : ι → ℝ) (p : ∀ i, 0 ≤ W i) (h : ∀ i, 0 ≤ A i)
    (l : ∀ i, 0 ≤ B i) (x : ∑ i, W i*A i^4 = 1) (y : ∑ i, W i*B i^4 = 1)
    (d : ∑ i, W i*(A i^3*B i) = u) (e : ∑ i, W i*(A i^2*B i^2) = f)
    (g : ∑ i, W i*(A i*B i^3) = v) : Allowed f u v := by
  let X := fun i => A i^2
  let Y := fun i => A i*B i
  let Z := fun i => B i^2
  have xx : ∑ i, W i*X i^2 = 1 := (sum_congr rfl fun i _ => by unfold X; ring).trans x
  have yy : ∑ i, W i*Y i^2 = f := (sum_congr rfl fun i _ => by unfold Y; ring).trans e
  have zz : ∑ i, W i*Z i^2 = 1 := (sum_congr rfl fun i _ => by unfold Z; ring).trans y
  have xy : ∑ i, W i*(X i*Y i) = u := (sum_congr rfl fun i _ => by unfold X Y; ring).trans d
  have yz : ∑ i, W i*(Y i*Z i) = v := (sum_congr rfl fun i _ => by unfold Y Z; ring).trans g
  refine ⟨?_,?_,?_,?_,?_,?_,gram_test W X Y Z p xx yy zz xy e yz⟩
  · rw [← e]; exact sum_nonneg fun i _ => mul_nonneg (p i) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  · have o := weighted_cs W X Z p
    rw [xx,zz,show ∑ i, W i*(X i*Z i) = f from e] at o
    nlinarith only [o,sq_nonneg (f-1)]
  · rw [← d]; exact sum_nonneg fun i _ => mul_nonneg (p i) (mul_nonneg (pow_nonneg (h i) _) (l i))
  · rw [← g]; exact sum_nonneg fun i _ => mul_nonneg (p i) (mul_nonneg (h i) (pow_nonneg (l i) _))
  · have o := weighted_cs W X Y p
    rwa [xx,yy,xy,one_mul] at o
  let V := fun i => W i*(A i*B i)
  have i : ∑ i, V i*A i^2 = u := (sum_congr rfl fun i _ => by unfold V; ring).trans d
  have j : ∑ i, V i*B i^2 = v := (sum_congr rfl fun i _ => by unfold V; ring).trans g
  have k : ∑ i, V i*(A i*B i) = f := (sum_congr rfl fun i _ => by unfold V; ring).trans e
  have o := weighted_cs V A B fun i => mul_nonneg (p i) (mul_nonneg (h i) (l i))
  rwa [i,j,k] at o

end
end Theory.OverlapDimension
