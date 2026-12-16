import FromAxioms.ScalarClustering
import FromAxioms.LatticeSkeleton

/-!
# Exponential weights in physical distance on the periodic square mesh

The bounds below have constants independent of both side length and
lattice spacing. They include the contribution of the diagonal.
-/
namespace FromAxioms.TorusDecay
open Real QuarticLattice MassiveGreen Finset ScaledGreen
noncomputable section
variable {n : ℕ}

theorem reverse (x : Axis n) : steps (-x) = steps x := by
  unfold steps
  rw [Fin.val_neg]
  split
  · subst x; simp
  · omega

theorem add (x y : Axis n) : steps (x+y) ≤ steps x + steps y := by
  unfold steps
  rw [Fin.val_add]
  by_cases h : x.val + y.val < (n+1)*(n+1)
  · rw [Nat.mod_eq_of_lt h]; omega
  rw [Nat.mod_eq_sub_mod (le_of_not_gt h),Nat.mod_eq_of_lt (by omega)]
  omega

def dist (i j : Site n) := time i j + time i.swap j.swap

theorem positive (i j : Site n) : 0 ≤ dist i j := by
  have := spacing_pos n
  unfold dist time
  positivity

theorem self (i : Site n) : dist i i = 0 := by simp [dist,time_zero]

theorem symm (i j : Site n) : dist i j = dist j i := by
  have h (x y : Axis n) : steps (x-y) = steps (y-x) := by rw [← reverse,neg_sub]
  unfold dist time
  rw [h j.1 i.1,h j.swap.1 i.swap.1]

theorem tri (i j k : Site n) : dist i k ≤ dist i j + dist j k := by
  have h (x y z : Axis n) :
      (steps (z-x) : ℝ) * spacing n ≤ (steps (y-x) : ℝ)*spacing n +
        (steps (z-y) : ℝ)*spacing n := by
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (spacing_pos n).le
    exact_mod_cast (show steps (z-x) ≤ steps (y-x) + steps (z-y) by
      simpa only [sub_add_sub_cancel,add_comm (y-x)] using add (y-x) (z-y))
  unfold dist time
  linarith only [h i.1 j.1 k.1,h i.swap.1 j.swap.1 k.swap.1]

theorem lip (i : Site n) : Lipschitz (dist i) := by
  intro b
  have h (x y : Axis n) : |(steps (x+1-y) : ℝ)*spacing n -
      (steps (x-y) : ℝ)*spacing n| ≤ spacing n := by
    have k := time_lip (n := n) (y,0) ((x,0),0)
    simpa [diff,nextSite,neighbor,time] using k
  unfold diff nextSite neighbor dist time
  split
  · simpa using h b.1.1 i.1
  · simpa using h b.1.2 i.2

def W (i j : Site n) := exp (dist i j/16)
def u (i j : Site n) := exp (-dist i j/16)

theorem mul (i j : Site n) : W i j * u i j = 1 := by
  rw [W,u,← exp_add,← add_div,add_neg_cancel,zero_div,exp_zero]

theorem one (i j : Site n) : 1 ≤ W i j := one_le_exp (div_nonneg (positive _ _) (by norm_num))

theorem triangle (i j k : Site n) : W i k ≤ W i j * W j k := by
  rw [W,W,W,← exp_add,← add_div]
  exact exp_le_exp.mpr (by gcongr; exact tri i j k)

theorem series (n : ℕ) :
    spacing n * (∑ x : Axis n, exp (-(x.val:ℝ)*spacing n/8)) ≤ 9 := by
  let z := exp (-spacing n/8)
  have k := spacing_pos n
  have p : 0 < z := exp_pos _
  have q : (spacing n+8)*z ≤ 8 := by
    have b := mul_le_mul_of_nonneg_right (add_one_le_exp (spacing n/8)) p.le
    rw [show exp (spacing n/8)*z = 1 by
      unfold z; rw [← exp_add,← add_div,add_neg_cancel,zero_div,exp_zero]] at b
    linarith
  have l : spacing n ≤ 9*(1-z) := by
    have a : z ≤ 1 := exp_le_one_iff.mpr (by linarith)
    nlinarith only [q,mul_nonneg (sub_nonneg.mpr (small n)) (sub_nonneg.mpr a)]
  have e (x : Axis n) : exp (-(x.val:ℝ)*spacing n/8) = z^x.val := by
    unfold z
    rw [← exp_nat_mul]
    congr 1
    ring
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun i => z^i)]
  refine (mul_le_mul_of_nonneg_right l (sum_nonneg (fun _ _ => by positivity))).trans ?_
  rw [mul_assoc,show 1-z = -(z-1) from by ring,neg_mul,mul_geom_sum]
  linarith only [pow_nonneg p.le ((n+1)*(n+1))]

def axis (j x : Axis n) := exp (-(steps (x-j):ℝ)*spacing n/8)

def half (x : Axis n) := exp (-(x.val:ℝ)*spacing n/8)

theorem by_half (x : Axis n) : axis 0 x ≤ half x + half (-x) := by
  have e : axis 0 x = half x ∨ axis 0 x = half (-x) := by
    unfold axis half steps
    rw [sub_zero]
    rcases le_total x.val ((n+1)*(n+1)-x.val) with h|h
    · left; rw [min_eq_left h]
    right
    rw [min_eq_right h,Fin.val_neg,if_neg]
    intro a
    subst x
    simp at h
  rcases e with e|e
  · rw [e]; exact le_add_of_nonneg_right (exp_pos _).le
  rw [e]; exact le_add_of_nonneg_left (exp_pos _).le

theorem invariant {G : Type} [AddCommGroup G] [Fintype G] (f : G → ℝ) (j : G) :
    ∑ x, (f (x-j) + f (-(x-j))) = 2*∑ x, f x := by
  rw [sum_add_distrib,two_mul]
  have h (g : G → ℝ) : ∑ x, g (x-j) = ∑ x, g x := Equiv.sum_comp (Equiv.subRight j) g
  rw [h f,h (fun x => f (-x)),show (∑ x, f (-x)) = ∑ x, f x from Equiv.sum_comp (Equiv.neg G) f]

theorem line (j : Axis n) : spacing n * ∑ x, axis j x ≤ 18 := by
  have b (x : Axis n) : axis j x ≤ half (x-j) + half (-(x-j)) := by
    have a := by_half (x-j)
    unfold axis at a
    rw [sub_zero] at a
    exact a
  have q := sum_le_sum (s := univ) (fun x _ => b x)
  rw [invariant half j] at q
  refine (mul_le_mul_of_nonneg_left q (spacing_pos n).le).trans ?_
  rw [mul_left_comm]
  have h : spacing n * (∑ x : Axis n, half x) ≤ 9 := series n
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by norm_num)

theorem volume (i : Site n) : spacing n^2 * ∑ j, u i j^2 ≤ 324 := by
  have t (j : Site n) : u i j ^ 2 = axis i.1 j.1 * axis i.2 j.2 := by
    rw [u,axis,axis,sq,← exp_add,← exp_add]
    unfold dist time
    simp only [Prod.fst_swap]
    congr 1
    ring
  simp_rw [t]
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum,← sum_mul]
  have b := mul_le_mul (line i.1) (line i.2)
    (mul_nonneg (spacing_pos n).le (sum_nonneg (fun _ _ => (exp_pos _).le))) (by norm_num)
  linarith only [b]

def envelope (m : ℝ) (i j : Site n) :=
  (W i j^2 * green m i j)^2 + green m i j^10 + u i j^2

def B := 4096 + (1 + 4*GreenPowers.level 9^(2*9+1)) + 324

theorem bpos : 0 < B := by unfold B GreenPowers.level; positivity

variable {m : ℝ}
theorem bound (hm : 1 ≤ m) (i : Site n) :
    spacing n^2 * ∑ j, envelope m i j ≤ B := by
  have k := spacing_pos n
  have s : spacing n ≤ m * spacing n := le_mul_of_one_le_left k.le hm
  have h := weighted hm (small n) k.le s (lip i) i (self i)
  have p := UniformGreen.all_powers (zero_lt_one.trans_le hm) (UniformGreen.fits hm n) i 9
  have e (j : Site n) : W i j ^ 2 = weight (dist i) j := by
    rw [W,weight,sq,← exp_add]; congr 1; ring
  unfold envelope B
  simp_rw [e]
  rw [sum_add_distrib,sum_add_distrib,mul_add,mul_add]
  have d := pow_le_pow_left₀ k.le s 2
  exact add_le_add (add_le_add
    ((mul_le_mul_of_nonneg_right d (sum_nonneg (fun _ _ => sq_nonneg _))).trans h)
    ((mul_le_mul_of_nonneg_right d (sum_nonneg (fun _ _ => by positivity))).trans p)) (volume i)

end
end FromAxioms.TorusDecay

/-!
# Weighted convolution bounds at a fixed coupling

The trial upper bound is the actual free Green function plus a decaying
remainder of unit amplitude. Its weighted cube is summable and square
summable. The tree estimate thus controls the cubic term without any
pointwise estimate on the divergent diagonal.
-/
namespace FromAxioms.TreeConvolution
open Real QuarticLattice MassiveGreen TorusDecay Finset
noncomputable section

theorem algebra {W u C : ℝ} (p : 1 ≤ W) (q : 0 < u) (e : W*u = 1) (h : 0 ≤ C) :
    let T := (W^2*C)^2 + C^10 + u^2
    W*C ≤ T ∧ (W*C)^2 ≤ T ∧ W*(C+u)^3 ≤ 8*T ∧ (W*(C+u)^3)^2 ≤ 64*T := by
  let T := (W^2*C)^2 + C^10 + u^2
  have a : 0 ≤ W := zero_le_one.trans p
  have b : u ≤ 1 := by simpa [e] using le_mul_of_one_le_left q.le p
  have x : C^2 ≤ (W^2*C)^2 :=
    pow_le_pow_left₀ h (le_mul_of_one_le_left h (one_le_pow₀ p)) _
  have y : C^4 ≤ (W^2*C)^2 + C^10 := by
    rcases le_total C 1 with w|w
    · exact ((pow_le_pow_of_le_one h w (show 2 ≤ 4 by norm_num)).trans x).trans
        (le_add_of_nonneg_right (by positivity))
    exact (pow_le_pow_right₀ w (show 4 ≤ 10 by norm_num)).trans
      (le_add_of_nonneg_left (by positivity))
  have f : W*C ≤ T := by
    unfold T
    linarith only [congrArg (fun z => z*(W*C)) e,sq_nonneg (W^2*C-u),pow_nonneg h 10,
      sq_nonneg (W^2*C),sq_nonneg u]
  have t : (W*C)^2 ≤ (W^2*C)^2 := by gcongr; exact le_self_pow₀ p (by norm_num)
  have v : (W*C)^2 ≤ T :=
    t.trans ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (sq_nonneg u)))
  have w : u^2 ≤ T := le_add_of_nonneg_left (by positivity)
  refine ⟨f,v,?_⟩
  rcases le_total u C with r|r
  · have z : W*(C+u)^3 ≤ 8*(W*C^3) := by
      rw [show 8*(W*C^3) = W*(C+C)^3 by ring]
      gcongr
    have d : W*C^3 ≤ T := by
      unfold T
      linarith only [sq_nonneg (W*C-C^2),t,y,pow_nonneg h 10,sq_nonneg u]
    have k : (W*C^3)^2 ≤ T := by
      unfold T
      linarith only [sq_nonneg (W^2*C-C^5),sq_nonneg (W^2*C),pow_nonneg h 10,sq_nonneg u]
    exact ⟨by linarith only [z,d],by linarith only [pow_le_pow_left₀ (by positivity) z 2,k]⟩
  have z : W*(C+u)^3 ≤ 8*u^2 := by
    calc
      _ ≤ W*(u+u)^3 := by gcongr
      _ = 8*u^2 := by linear_combination 8*u^2*e
  have d := pow_le_pow_of_le_one q.le b (show 2 ≤ 4 by norm_num)
  exact ⟨by linarith only [z,w],by linarith only [pow_le_pow_left₀ (by positivity) z 2,w,d]⟩

variable {n : ℕ} {m t : ℝ} {w : Site n → ℝ}

theorem env (hm : 1 ≤ m) (i j : Site n) :
    W i j*green m i j ≤ envelope m i j ∧ (W i j*green m i j)^2 ≤ envelope m i j ∧
    W i j*(green m i j+u i j)^3 ≤ 8*envelope m i j ∧
    (W i j*(green m i j+u i j)^3)^2 ≤ 64*envelope m i j :=
  algebra (one i j) (exp_pos _) (TorusDecay.mul i j)
    (nonneg (zero_lt_one.trans_le hm) i j)

theorem mass (hm : 1 ≤ m) (hu : ∀ z, w z ≤ spacing n^2) (i : Site n) :
    ∑ z, w z * envelope m i z ≤ B := by
  refine le_trans ?_ (bound hm i)
  rw [mul_sum]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hu z)
    ((sq_nonneg _).trans (env hm i z).2.1)

theorem pair_bound {X Y C T R : ℝ} (x : 0 ≤ X) (y : Y ≤ C+1)
    (p : X + X^2 ≤ T) (q : C^2 ≤ R) : X*Y ≤ T+R := by
  linarith only [mul_le_mul_of_nonneg_left y x,p,q,sq_nonneg (X-C),sq_nonneg C,sq_nonneg X]

theorem pair_sum (hm : 1 ≤ m) (hw : ∀ z, 0 ≤ w z) (hu : ∀ z, w z ≤ spacing n^2)
    (i j : Site n) (X Y : Site n → ℝ) {L : ℝ} (l : 0 ≤ L)
    (p : ∀ z, 0 ≤ X z) (b : ∀ z, X z+(X z)^2 ≤ L*envelope m i z)
    (q : ∀ z, Y z ≤ W j z * green m j z + 1) :
    ∑ z, w z * (X z*Y z) ≤ L*B+B := by
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (mass hm hu i) l) (mass hm hu j))
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  rw [mul_left_comm L,← mul_add]
  exact mul_le_mul_of_nonneg_left
    (pair_bound (p z) (q z) (b z) (env hm j z).2.1) (hw z)

def Trial (m : ℝ) (D : Site n → Site n → ℝ) : Prop :=
  ∀ i j, W i j * |D i j - green m i j| ≤ 1

variable {D : Site n → Site n → ℝ}

theorem Trial.upper (h : Trial m D) (i j : Site n) : D i j ≤ green m i j + u i j := by
  have e := le_of_mul_le_mul_left ((h i j).trans_eq (TorusDecay.mul i j).symm)
    (exp_pos _)
  linarith only [le_trans (le_abs_self _) e]

theorem Trial.conv (h : Trial m D) (hm : 1 ≤ m) (i j : Site n) :
    W i j * D i j ≤ W j i * green m j i + 1 := by
  have e := mul_le_mul_of_nonneg_left (h.upper i j) (show 0 ≤ W i j from (exp_pos _).le)
  rw [mul_add,TorusDecay.mul,GreenScales.symmetric (zero_lt_one.trans_le hm) j i] at e
  rwa [show W j i = W i j by rw [W,W,TorusDecay.symm]]

open LatticeGriffiths (two)
open LatticeSkeleton (deficit)

theorem exchange (m t : ℝ) (hw : ∀ z, 0 ≤ w z) (i j : Site n) :
    two m t w hw i j = two m t w hw j i := by
  have p (x : Space n) : x i*x j = x j*x i := mul_comm _ _
  unfold two
  simp_rw [p]

theorem cubic (hm : 1 ≤ m) (hw : ∀ z, 0 ≤ w z) (hu : ∀ z, w z ≤ spacing n^2)
    (p : ∀ i j, 0 ≤ D i j) (h : Trial m D) (i j : Site n) :
    W i j * ∑ z, w z * D i z ^ 3 * D z j ≤ 73*B := by
  let X (z : Site n) := W i z * D i z ^ 3
  let Y (z : Site n) := W z j * D z j
  have v (z) : 0 ≤ X z := mul_nonneg (exp_pos _).le (pow_nonneg (p _ _) _)
  have b (z) : X z + X z ^ 2 ≤ 72 * envelope m i z := by
    have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (p i z) (h.upper i z) 3)
      (show 0 ≤ W i z from (exp_pos _).le)
    have q := (env hm i z).2.2
    have k : X z ≤ 8 * envelope m i z := a.trans q.1
    have l : X z^2 ≤ 64 * envelope m i z := (pow_le_pow_left₀ (v z) a 2).trans q.2
    linarith only [k,l]
  have a := pair_sum hm hw hu i j X Y (by norm_num : (0:ℝ) ≤ 72) v b
    (fun z => h.conv hm z j)
  refine le_trans ?_ (a.trans_eq (by ring))
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  refine (mul_le_mul_of_nonneg_right (triangle i z j)
    (mul_nonneg (mul_nonneg (hw z) (pow_nonneg (p _ _) _)) (p z j))).trans_eq ?_
  unfold X Y
  ring

theorem tree (hm : 1 ≤ m) (ht : 0 ≤ t) (hw : ∀ z, 0 ≤ w z)
    (hu : ∀ z, w z ≤ spacing n^2) (h : Trial m (two m t w hw)) (i j : Site n) :
    W i j * |deficit m t w hw i i i j| ≤ 24*t*(73*B) := by
  have hp := zero_lt_one.trans_le hm
  obtain ⟨p,q⟩ := LatticeSkeleton.skeleton hp ht hw i i i j
  rw [abs_of_nonneg p]
  refine (mul_le_mul_of_nonneg_left q (show 0 ≤ W i j from (exp_pos _).le)).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans (le_of_eq ?_) (cubic hm hw hu (LatticeGriffiths.positive hp ht hw) h i j)
  congr 1
  apply sum_congr rfl
  intro z _
  rw [exchange m t hw z i]
  ring

theorem linear (hm : 1 ≤ m) (hw : ∀ z, 0 ≤ w z) (hu : ∀ z, w z ≤ spacing n^2)
    (h : Trial m D) (i j : Site n) :
    ∑ z, w z * ((W i z * green m i z) * (W z j * D z j)) ≤ 3*B := by
  refine (pair_sum hm hw hu i j (fun z => W i z * green m i z)
    (fun z => W z j * D z j) (by norm_num : (0:ℝ) ≤ 2) ?_ ?_
      (fun z => h.conv hm z j)).trans_eq (by ring)
  · exact fun z => mul_nonneg (exp_pos _).le (nonneg (zero_lt_one.trans_le hm) i z)
  intro z
  linarith only [(env hm i z).1,(env hm i z).2.1]

theorem row (hm : 1 ≤ m) (hw : ∀ z, 0 ≤ w z) (hu : ∀ z, w z ≤ spacing n^2)
    (i : Site n) : ∑ z, w z * (W i z * green m i z) ≤ B :=
  le_trans (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (env hm i z).1 (hw z)) (mass hm hu i)

end
end FromAxioms.TreeConvolution
