import math.KitaevVacua
import math.KitaevFilter
import math.KitaevPropagation

/-!
# Local approximations to the spectral flow

Adapted from [kitaev-bound v1.1.1](https://github.com/Kuprel/kitaev-bound/tree/d7f364286a9541c6ddc26dc9147a0b54c993e385/Kitaev/Upper).
Source sections in order are `Taper`, `LocalSquare`, `LocalFlow`, `CoreTime`, `Shells`, `BlendWeight`.
-/

open Matrix Filter Set Theory Theory.ManyBitPauli Theory.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval


namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ}


/-! ### Quadratic weights for a finite sum of local supercharges -/

namespace Taper

def w (L : ℕ) (i : ℕ) : ℝ := (i+1 : ℝ)*(L-(i:ℝ))

theorem end_zero (L : ℕ) : w L L = 0 := by simp [w]
theorem nn {L i : ℕ} (h : i ≤ L) : 0 ≤ w L i := by
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast h))

def A (L : ℕ) : ℝ := ∑ j ∈ Finset.range L, w L j ^ 2
def Bsum (L : ℕ) : ℝ := ∑ j ∈ Finset.range L, w L j * w L (j+1)

theorem power_totals (L : ℕ) :
    A L = ((L:ℝ)+1)*(((L:ℝ)+1)^2-1)*(((L:ℝ)+1)^2+1)/30 ∧
    Bsum L = ((L:ℝ)+1)*(((L:ℝ)+1)^2-1)*(((L:ℝ)+1)^2-4)/30 := by
  let f (x : ℝ) := x*(x+1)/2
  let g (x : ℝ) := x*(x+1)*(2*x+1)/6
  let h (x : ℝ) := x*(x+1)*(2*x+1)*(3*x^2+3*x-1)/30
  let P (x : ℝ) := h x - 2*((L:ℝ)+1)*(f x)^2 + ((L:ℝ)+1)^2*g x
  let D (x : ℝ) := 2*(f x)^2 - (3*(L:ℝ)+2)*g x + (L:ℝ)*((L:ℝ)+1)*f x
  have step (n : ℕ) :
      (∑ j ∈ Finset.range n, w L j ^ 2) = P n ∧
      (∑ j ∈ Finset.range n, w L j * w L (j+1)) = P n + D n := by
    induction n with
    | zero => simp [P,D,h,g,f]
    | succ n ih =>
      rw [Finset.sum_range_succ,ih.1,Finset.sum_range_succ,ih.2]
      simp only [w,P,D,h,g,f,Nat.cast_succ]
      constructor <;> ring
  rw [A,Bsum,(step L).1,(step L).2]
  dsimp [P,D,h,g,f]
  constructor <;> ring


theorem bounds {L : ℕ} (hL : 2 ≤ L) :
    0 < Bsum L ∧ Bsum L ≤ A L ∧ A L - Bsum L = (5/(((L:ℝ)+1)^2-4))*Bsum L := by
  have l : (2:ℝ) ≤ L := by exact_mod_cast hL
  have p : 0 < ((L:ℝ)+1)^2-4 := by nlinarith
  have p' : 0 < ((L:ℝ)+1)^2-1 := by linarith
  rw [(power_totals L).1,(power_totals L).2]
  refine ⟨by positivity,?_,?_⟩
  · gcongr;linarith
  field_simp
  ring

variable {A₀ : Type*} [Ring A₀] [Algebra ℝ A₀]

def block (w : ℕ → ℝ) (R : ℕ → A₀) (l : ℕ) := ∑ i ∈ Finset.range l, w i • R i

theorem add_site {w : ℕ → ℝ} {R : ℕ → A₀} {n : ℕ}
    (h : ∀ i, i+1 < n → R i*R n + R n*R i = 0) :
    block w R n * R n + R n * block w R n =
    ∑ i ∈ Finset.range n, if i+1 = n then w i • (R i*R n + R n*R i) else 0 := by
  simp only [block,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [smul_mul_assoc,mul_smul_comm,← smul_add]
  split
  · rfl
  · rw [h i (by have := Finset.mem_range.mp hi;omega),smul_zero]

def diagonal (w : ℕ → ℝ) (R : ℕ → A₀) (i : ℕ) := (w i ^ 2) • (R i*R i)
def pair (w : ℕ → ℝ) (R : ℕ → A₀) (i : ℕ) :=
  (w i*w (i+1)) • (R i*R (i+1) + R (i+1)*R i)

theorem expand {w : ℕ → ℝ} {R : ℕ → A₀} {n : ℕ}
    (h : ∀ i j, i+1 < j → j < n → R i*R j + R j*R i = 0) :
    block w R n * block w R n =
      (∑ i ∈ Finset.range n, diagonal w R i) + ∑ i ∈ Finset.range (n-1), pair w R i := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    have e : block w R (n+1) = block w R n + w n • R n := Finset.sum_range_succ ..
    have z := add_site (w:=w) (R:=R) (n:=n) (fun i g => h i n g (by omega))
    have v : block w R (n+1) * block w R (n+1) =
        block w R n * block w R n + diagonal w R n +
        w n • (block w R n * R n + R n * block w R n) := by
      rw [e,add_mul,mul_add,mul_add,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
        smul_mul_assoc,smul_smul,smul_add,diagonal,pow_two]
      abel
    rw [v,ih (fun i j a b => h i j a (by omega)),z,Finset.sum_range_succ _ n]
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_eq_single_of_mem (f:=fun i => if i+1=n+1 then
          w i • (R i*R (n+1)+R (n+1)*R i) else (0:A₀)) n (Finset.mem_range.mpr (by omega)),if_pos rfl,
        smul_smul,mul_comm (w (n+1)),show n+1+1-1=n+1 from rfl,Finset.sum_range_succ (pair w R)]
      · simp only [pair,Nat.add_sub_cancel]; abel
      · intro i _ hi
        rw [if_neg (by omega)]


variable {L : ℕ}

def blend (L : ℕ) (c : ℕ → ℝ) (x : Register N) :=
  ∑ i ∈ Finset.range L, c i • (shift N).t i x

def unitSq (N : ℕ) [NeZero N] (s : ℝ) := r N s 0 * r N s 0
def cross (N : ℕ) [NeZero N] (s : ℝ) := (2:ℝ) • h N s - unitSq N s

def diagWt (L i : ℕ) := (w L i)^2
def pairWt (L i : ℕ) := w L i * w L (i+1)

def testSq (N : ℕ) [NeZero N] (s : ℝ) (L : ℕ) :=
  blend L (diagWt L) (unitSq N s) + blend L (pairWt L) (cross N s)

def localH (N : ℕ) [NeZero N] (s : ℝ) (L : ℕ) :=
  (2*Bsum L)⁻¹ • (testSq N s L - (A L-Bsum L) • unitSq N s)

theorem apart (i j : ℕ) (p : i+1 < j) (q : j+1 < N) :
    r N s i * r N s j + r N s j * r N s i = 0 := by
  have e := congrArg ((shift N).t i) (r_far s (j-i) (by omega) (by omega : j-i+1 < N))
  simpa only [map_add,map_mul,tr,add_zero,show (i:ℤ)+↑(j-i:ℕ)=j by omega,map_zero] using e

theorem cross_eq (hN : 2 < N) (s : ℝ) :
    cross N s = r N s 0 * r N s 1 + r N s 1 * r N s 0 := by
  rw [cross,unitSq,← h_eq hN,smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul]
  abel

theorem sq_eq (hN : 2 < N) (hL : L < N) (s : ℝ) :
    let u := block (w L) (fun i => r N s i) L
    u*u = testSq N s L := by
  let R := fun i : ℕ => r N s i
  have p (i j : ℕ) (v : i+1 < j) (u : j < L) :
      R i*R j + R j*R i = 0 := apart i j v (by omega)
  have t : (∑ i ∈ Finset.range (L-1), pair (w L) R i) = ∑ i ∈ Finset.range L, pair (w L) R i := by
    cases L with
    | zero => rfl
    | succ k => rw [Finset.sum_range_succ _ k]; simp [pair,end_zero]
  dsimp only
  rw [expand p,t,testSq,blend,blend,unitSq,cross_eq hN]
  simp only [diagonal,diagWt,R,map_mul,tr,add_zero,pair,pairWt,map_add,Nat.cast_succ]

theorem test_nonneg (hN : 2 < N) (hL : L < N) (s : ℝ) :
    0 ≤ testSq N s L := by
  let u := block (w L) (fun i => r N s i) L
  have e : star u = u := by simp [u,block,star_sum,rself (show 1 < N by omega)]
  exact (star_mul_self_nonneg u).trans_eq ((congrArg (· * u) e).trans (sq_eq hN hL s))

theorem blend_total (L : ℕ) (c : ℕ → ℝ) (x : Register N) :
    (shift N).S (blend L c x) = (∑ i ∈ Finset.range L, c i) • (shift N).S x := by
  rw [blend,Finset.sum_smul]
  have e (v : ℕ → Register N) :
      (shift N).S (∑ i ∈ Finset.range L, v i) = ∑ i ∈ Finset.range L, (shift N).S (v i) := by
    simp only [Shift.S,map_sum]
    exact Finset.sum_comm
  rw [e]
  simp only [Shift.S_real,Shift.S_t]

theorem local_total (hL : 2 ≤ L) (s : ℝ) :
    (shift N).S (localH N s L) = H N s := by
  rw [localH,testSq,Shift.S_real,Shift.S_sub,Shift.S_add,blend_total,blend_total,Shift.S_real,
    cross,Shift.S_sub,Shift.S_real,H]
  change (2*Bsum L)⁻¹ • (A L • (shift N).S (unitSq N s) +
    Bsum L • ((2:ℝ) • (shift N).S (h N s) - (shift N).S (unitSq N s)) -
      (A L - Bsum L) • (shift N).S (unitSq N s)) = _
  have p := (bounds hL).1
  apply (inv_smul_eq_iff₀ (by positivity : 2*Bsum L ≠ 0)).mpr
  module

end Taper

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval


namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ}


namespace Taper
variable {L : ℕ}


/-! ### Bounds and symmetries of the local square -/

theorem unit_eq (hN : 1 < N) (s : ℝ) :
    unitSq N s = (1-(p N).e 0) + (2*s) • (1-(p N).e 0) + s^2 • (1 : Register N) :=
  r_sq hN s 0

theorem unit_norm (hs : s ∈ Icc 0 (1/96)) :
    ‖unitSq N s‖ ≤ 2 := by
  have e : ‖r N s 0‖ ≤ 5/4 := by
    rw [r]
    apply (normR _ (siteB _).norm).trans
    rw [a]
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_one,Real.norm_eq_abs,abs_of_nonneg hs.1]
    linarith [pn ((p N).proj 0).one_sub,hs.2]
  exact (norm_mul_le ..).trans ((mul_self_le_mul_self (norm_nonneg _) e).trans (by norm_num))

theorem cross_norm (hs : s ∈ Icc 0 (1/96)) : ‖cross N s‖ ≤ 6 := by
  have h : ‖h N s‖ ≤ 2 := by
    have q := norm_add_le (h N s-h N 0) (h N 0)
    rw [sub_add_cancel] at q
    linarith [nh_diff (N:=N) ⟨hs.1,hs.2.trans (by norm_num)⟩,nh0 (N:=N),hs.2]
  rw [cross]
  apply (norm_sub_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  linarith [unit_norm (N:=N) hs]

theorem unit_comm (hN : 1 < N) {x : Register N} (a : Commute x (Z N 0)) (s : ℝ) :
    Commute x (unitSq N s) := by
  rw [unit_eq hN]
  exact ((p_comm a).add_right ((p_comm a).smul_right _)).add_right ((Commute.one_right _).smul_right _)

theorem unit_off (hN : 1 < N) (s : ℝ) : Off 0 2 (unitSq N s) :=
  fun _ _ hg hi => unit_comm hN (far_site hg hi).1 s

theorem cross_off (hN : 1 < N) (s : ℝ) : Off 0 2 (cross N s) :=
  fun i g hg hi => ((offh s i g hg hi).smul_right _).sub_right (unit_off hN s i g hg hi)

theorem blend_even {x : Register N} (h : EvenOp x) (L : ℕ) (c : ℕ → ℝ) :
    EvenOp (blend L c x) :=
  by
    apply Commute.sum_right
    intro i _
    exact (h.shift i).smul_right _

theorem local_even (hN : 1 < N) (s : ℝ) (L : ℕ) : EvenOp (localH N s L) := by
  have e : EvenOp (unitSq N s) := unit_comm hN (PiZ _) _
  have f : EvenOp (cross N s) := ((Ph s).smul_right _).sub_right e
  exact (((blend_even e _ _).add_right (blend_even f _ _)).sub_right
    (e.smul_right _)).smul_right _

theorem unit_sa (hN : 1 < N) (s : ℝ) : IsSelfAdjoint (unitSq N s) := by
  rw [isSelfAdjoint_iff,unitSq,star_mul,rself hN]

theorem local_sa (hN : 2 < N) (hL : L < N) (s : ℝ) : IsSelfAdjoint (localH N s L) :=
  (IsSelfAdjoint.all _).smul ((IsSelfAdjoint.of_nonneg (test_nonneg hN hL s)).sub
    ((IsSelfAdjoint.all _).smul (unit_sa (by omega) _)))

theorem local_lower (hN : 2 < N) (hL : 2 ≤ L) (k : L < N) (hs : s ∈ Icc 0 (1/96)) :
    (-(5/(((L:ℝ)+1)^2-4))) • (1:Register N) ≤ localH N s L := by
  obtain ⟨p,q,e⟩ := bounds hL
  have t := leR (unit_sa (show 1 < N by omega) s) (unit_norm hs)
  have u := smul_le_smul_of_nonneg_left t (sub_nonneg.mpr q)
  apply le_trans _ (smul_le_smul_of_nonneg_left
    (sub_le_sub (test_nonneg hN k s) u) (by positivity : 0 ≤ (2*Bsum L)⁻¹))
  rw [zero_sub,smul_neg,smul_smul,smul_smul,e,← neg_smul]
  apply le_of_eq
  congr 1
  field_simp

theorem blend_cont {x : ℝ → Register N} (h : Continuous x) (L : ℕ) (c : ℕ → ℝ) :
    Continuous (fun t => blend L c (x t)) := by
  apply continuous_finsetSum
  intro i _
  exact (continuous_const (y:=c i)).smul ((autoL ((shift N).t i)).continuous.comp h)

theorem local_cont (hN : 1 < N) (L : ℕ) :
    Continuous (fun t : ℝ => localH N t L) := by
  have u : Continuous (unitSq N) := by
    simp_rw [show unitSq N = _ from funext (unit_eq hN)]
    fun_prop
  have v : Continuous (h N) := by
    rw [show h N = _ from funext (h_form (N:=N))]
    fun_prop
  have a : Continuous (cross N) := ((continuous_const (y:=(2:ℝ))).smul v).sub u
  exact (continuous_const (y:=(2*Bsum L)⁻¹)).smul
    (((blend_cont u L (diagWt L)).add (blend_cont a L (pairWt L))).sub
    ((continuous_const (y:=A L-Bsum L)).smul u))

end Taper

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval

open Band

/-! ### Spatial tails at the reduced norm -/

namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ}

theorem short_wave (k : ℕ) {t : ℝ} (ht : 25/4*t ≤ k) :
    Real.exp (41/10*t) * (k:ℝ)^16 ≤ (1024:ℝ)^16 / 256 * 2^k := by
  let a := (k:ℝ)/32
  have a0 : 0 ≤ a := by dsimp [a]; positivity
  have h : a^16 ≤ Real.exp a * (16:ℕ).factorial :=
    (div_le_iff₀ (by positivity : (0:ℝ) < (16:ℕ).factorial)).mp
      (Real.pow_div_factorial_le_exp a a0 16)
  have u : Real.exp (69/100) ≤ 2 :=
    (Real.le_log_iff_exp_le (by norm_num)).mp (by linarith [Real.log_two_gt_d9])
  have m : Real.exp (41/10*t)*Real.exp a ≤ 2^k := by
    rw [← Real.exp_add]
    apply (Real.exp_le_exp.mpr (show 41/10*t+a ≤ (k:ℝ)*(69/100) by dsimp [a]; linarith [Nat.cast_nonneg (α:=ℝ) k])).trans
    rw [Real.exp_nat_mul]
    gcongr
  calc
    _ = Real.exp (41/10*t) * (32^16*a^16) := by unfold a;ring
    _ ≤ Real.exp (41/10*t) * (32^16*(Real.exp a * (16:ℕ).factorial)) := by gcongr
    _ = (32^16*(↑(16:ℕ).factorial:ℝ)) * (Real.exp (41/10*t)*Real.exp a) := by ring
    _ ≤ _ := by gcongr;norm_num [Nat.factorial]

theorem sharp_tail (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (m : ℕ)
    {x : Register N} (hx : Off 0 2 x) {b : ℝ} (hb : ‖x‖ ≤ b)
    {t r : ℝ} (ht : |t| ≤ r) (hr : timeScale ≤ r) :
    tail m (evolve (H N s) t x) * ((m:ℝ)+1)^16 ≤ b*(25/4*r)^16 := by
  have p := (norm_nonneg x).trans hb
  have v : 1024 ≤ 25/4*r := by unfold timeScale at hr;linarith
  by_cases a : (m:ℝ)+1 ≤ 25/4*r
  · have n := tail_norm m (evolve (H N s) t x)
    rw [evolve_norm (Hself hN _)] at n
    exact mul_le_mul (n.trans hb) (pow_le_pow_left₀ (by positivity) a _) (by positivity) p
  have hm : 6 ≤ m := by
    have z : (6:ℝ) ≤ m := by linarith
    exact_mod_cast z
  have w := physical_light hN hs hx hb hm t
  rw [mul_comm (256:ℝ) b] at w
  have z := short_wave (m+1) (t:=|t|) (by push_cast;linarith)
  rw [Nat.cast_succ] at z
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(m+1))
  rw [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right w (by positivity)).trans
  rw [mul_assoc, mul_assoc b _ ((2:ℝ)^_),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ p
  have u := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) v 16)
    (show 0 ≤ (2:ℝ)^(m+1) by positivity)
  linarith

theorem evolution_bound (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (m : ℕ)
    {x : Register N} (hx : Off 0 2 x) {b : ℝ} (hb : ‖x‖ ≤ b)
    {u t : ℝ} (ht : |u| ≤ timeScale*|t|) :
    tail m (evolve (H N s) u x) ≤
      (b*(25/4*timeScale)^16 / ((m:ℝ)+1)^16) * (max 1 |t|)^16 := by
  have v := timeScale_pos
  have k := mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) |t|) v.le
  have l := mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) |t|) v.le
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply (sharp_tail hN hs m hx hb (ht.trans k) (by rw [mul_one] at l; exact l)).trans_eq
  rw [mul_assoc b, ← mul_pow, mul_assoc]

theorem residual_window (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (m : ℕ) (t : ℝ) :
    tail m (window (H N s) (residual N) t) ≤
      (1/2*(25/4*timeScale)^16 / ((m:ℝ)+1)^16) * timeScale * (max 1 |t|)^17 := by
  apply (tail_interval m (evol_int _ _ 0 (timeScale*t)) (fun u hu =>
    evolution_bound hN hs m residual_off (residual_norm hN) (interval_length hu))).trans
  rw [sub_zero, abs_mul, abs_of_pos timeScale_pos]
  have := timeScale_pos
  calc
    _ ≤ _ * (timeScale * max 1 |t|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_right _ _) this.le)
          (by positivity)
    _ = _ := by ring

def reach : ℕ := 10800
theorem reach_pos : 0 < reach := by decide

theorem residual_length (m : ℕ) :
    (1/2*(25/4*timeScale)^16 / ((m:ℝ)+1)^16) * 8 ≤
      (1/1000:ℝ)*((reach:ℝ)/((m:ℝ)+1))^16 := by
  rw [div_mul_eq_mul_div,div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num [reach,timeScale]) (by positivity)

theorem reduced_tail (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (m : ℕ) :
    tail m (reduced N s) ≤ (timeScale/1000) * ((reach:ℝ)/((m:ℝ)+1))^16 := by
  let a := 1/2*(25/4*timeScale)^16 / ((m:ℝ)+1)^16
  have v := timeScale_pos
  have e (t : ℝ) : tail m (f t • window (H N s) (residual N) t) ≤ a*timeScale*moment t := by
    rw [tail_smul (f_nn t)]
    exact (mul_le_mul_of_nonneg_left (residual_window hN hs m t) (f_nn t)).trans_eq
      (by unfold a moment;ring)
  have l : 0 ≤ s := hs.1
  rw [reduced,tail_smul (by positivity)]
  apply (mul_le_of_le_one_left (tail_nn ..) (inv_le_one_of_one_le₀ (by linarith))).trans
  apply (tail_int m (drive_int (Hself hN s) (residual N))
    (moment_int.const_mul _) e).trans
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left moment_sharp (by positivity)).trans
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (residual_length m) v.le).trans_eq (by ring)

theorem low_length (m : ℕ) :
    (3/2*(25/4*timeScale)^16 / ((m:ℝ)+1)^16) * 8 ≤
      (1/100:ℝ)*((reach:ℝ)/((m:ℝ)+1))^16 := by
  rw [div_mul_eq_mul_div,div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num [reach,timeScale]) (by positivity)

theorem low_sharp (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (m : ℕ) :
    tail m (low (H N s) (V N)) ≤ (1/100:ℝ)*((reach:ℝ)/((m:ℝ)+1))^16 := by
  let a := 3/2*(25/4*timeScale)^16 / ((m:ℝ)+1)^16
  have v := timeScale_pos
  have e (t : ℝ) : tail m (f t • evolve (H N s) (timeScale*t) (V N)) ≤ a*moment t := by
    rw [tail_smul (f_nn t)]
    have z := evolution_bound hN hs m offV nV (t:=t) (u:=timeScale*t) (by rw [abs_mul,abs_of_pos v])
    apply (mul_le_mul_of_nonneg_left z (f_nn t)).trans
    rw [moment, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left ..) (by decide : 16 ≤ 17))
      (f_nn t)
  apply (tail_int m (low_int (Hself hN s) (V N))
    (moment_int.const_mul _) e).trans
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left moment_sharp (by positivity)).trans (low_length m)

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval

open Band


namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ} {m : ℕ}

/-! ### Two shorter radii for the spectral-flow generator -/

theorem early (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (hm : 3200 ≤ m)
    {t : ℝ} (ht : 25/4*|t| ≤ m) :
    tail m (evolve (H N s) t (residual N)) ≤ 1/20000 := by
  have v := physical_light hN hs residual_off (residual_norm hN) (by omega : 6 ≤ m) t
  let n := m+1-24
  have e : Real.exp (41/10 * |t|) ≤ (2:ℝ)^n := by
    have a : (3200:ℝ) ≤ m := by exact_mod_cast hm
    have b : (n:ℝ)+24 = m+1 := by exact_mod_cast (by dsimp [n];omega : n+24=m+1)
    have c : Real.exp (69/100) ≤ 2 :=
      (Real.le_log_iff_exp_le (by norm_num)).mp (by linarith [Real.log_two_gt_d9])
    apply (Real.exp_le_exp.mpr (show 41/10*|t| ≤ (n:ℝ)*(69/100) by linarith)).trans
    rw [Real.exp_nat_mul]
    gcongr
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(m+1))
  apply v.trans
  rw [show m+1=n+24 by dsimp [n];omega,pow_add]
  linarith [Real.exp_pos (41/10 * |t|)]

theorem pick_time {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    ∃ u : ℝ, |u| ≤ a ∧ |u| ≤ |t| ∧ |t-u| = remain a t := by
  rcases le_total |t| a with v|v
  · exact ⟨t,v,le_rfl,by rw [remain,max_eq_left (sub_nonpos.mpr v),sub_self,abs_zero]⟩
  rw [remain,max_eq_right (sub_nonneg.mpr v)]
  rcases le_total 0 t with p|p
  · rw [abs_of_nonneg p] at v ⊢
    exact ⟨a,(abs_of_nonneg ha).le,by rwa [abs_of_nonneg ha],abs_of_nonneg (sub_nonneg.mpr v)⟩
  rw [abs_of_nonpos p] at v ⊢
  refine ⟨-a,by rw [abs_neg,abs_of_nonneg ha],by rwa [abs_neg,abs_of_nonneg ha],?_⟩
  rw [abs_of_nonpos (by linarith : t- -a ≤ 0)]
  ring

def allowance (a t : ℝ) := 1/20000*|t| + 1/2*remain a t

theorem window_split (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (hm : 3200 ≤ m)
    {a : ℝ} (ha : 0 ≤ a) (h : 25/4*(timeScale*a) ≤ m) (t : ℝ) :
    tail m (window (H N s) (residual N) t) ≤ timeScale * allowance a t := by
  obtain ⟨u,p,q,r⟩ := pick_time ha t
  have j := tail_interval m (evol_int (H N s) (residual N) 0 (timeScale*u)) (C:=1/20000)
    (fun v hv => early hN hs hm (by
      apply le_trans _ h
      have := timeScale_pos
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (interval_length hv).trans (mul_le_mul_of_nonneg_left p this.le)))
  have k := tail_interval m (evol_int (H N s) (residual N) (timeScale*u) (timeScale*t))
    (C:=1/2) (fun v _ => by
      apply (tail_norm ..).trans
      rw [evolve_norm (Hself hN _)]
      exact residual_norm hN)
  rw [sub_zero,abs_mul,abs_of_pos timeScale_pos] at j
  rw [← mul_sub,abs_mul,abs_of_pos timeScale_pos,r] at k
  rw [window,← intervalIntegral.integral_add_adjacent_intervals
    (evol_int _ _ 0 (timeScale*u)) (evol_int _ _ _ _)]
  have b (x z : Register N) : tail m (x+z) ≤ tail m x + tail m z := by
    rw [tail,map_add]
    exact norm_add_le ..
  apply (b ..).trans
  unfold allowance
  linarith [mul_le_mul_of_nonneg_left q timeScale_pos.le]

theorem first_int : Integrable (fun t : ℝ => f t * |t|) volume := by
  apply moment_int.mono' (f_cont.mul continuous_id.abs).aestronglyMeasurable
  exact ae_of_all _ fun t => by
    change ‖f t * |t|‖ ≤ moment t
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (f_nn _) (abs_nonneg _))]
    exact moment_one t

theorem beyond (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (hm : 3200 ≤ m)
    {a b : ℝ} (ha : 0 ≤ a) (h : 25/4*(timeScale*a) ≤ m)
    (hcost : (∫ t, f t * remain a t) ≤ 2*b) :
    tail m (reduced N s) ≤ (1/20000+b)*timeScale := by
  have d : Integrable (fun t : ℝ => f t * remain a t) volume := by
    apply first_int.mono' (f_cont.mul (by unfold remain; fun_prop : Continuous (remain a))).aestronglyMeasurable
    refine ae_of_all _ fun t => ?_
    change ‖f t * remain a t‖ ≤ f t * |t|
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (f_nn _) (remain_nn _ _))]
    exact mul_le_mul_of_nonneg_left (remain_le ha t) (f_nn _)
  let g (t : ℝ) := 1/20000*(f t*|t|)+1/2*(f t * remain a t)
  have i : Integrable g volume := (first_int.const_mul _).add (d.const_mul _)
  have q (t : ℝ) : tail m (f t • window (H N s) (residual N) t) ≤ g t * timeScale := by
    rw [tail_smul (f_nn t)]
    exact (mul_le_mul_of_nonneg_left (window_split hN hs hm ha h t) (f_nn t)).trans_eq
      (by unfold allowance g;ring)
  have z : 0 ≤ s := hs.1
  rw [reduced,tail_smul (by positivity)]
  apply (mul_le_of_le_one_left (tail_nn ..) (inv_le_one_of_one_le₀ (by linarith))).trans
  apply (tail_int m (drive_int (Hself hN s) (residual N)) (i.mul_const _) q).trans
  rw [integral_mul_const]
  apply mul_le_mul_of_nonneg_right _ timeScale_pos.le
  unfold g
  rw [integral_add (first_int.const_mul _) (d.const_mul _),integral_const_mul,integral_const_mul]
  linarith [avg_first]

theorem core_norm (hN : 2 < N) (hs : 0 ≤ s) : ‖reduced N s‖ ≤ 206/1000*timeScale := by
  have a (t : ℝ) :
      ‖f t • window (H N s) (residual N) t‖ ≤ 1/2*timeScale*(f t * |t|) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (f_nn _)]
    apply (mul_le_mul_of_nonneg_left (window_norm (Hself hN _) (residual N) t) (f_nn _)).trans
    have := timeScale_pos
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (residual_norm hN) (by positivity : 0 ≤ timeScale*|t|)) (f_nn _)).trans_eq
    ring
  rw [reduced,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by linarith))).trans
  apply (norm_integral_le_of_norm_le (first_int.const_mul _) (ae_of_all _ a)).trans
  rw [integral_const_mul]
  linarith [mul_le_mul_of_nonneg_left avg_first timeScale_pos.le]

theorem core_half (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) :
    tail 3200 (reduced N s) ≤ 32/1000*timeScale := by
  apply (beyond hN hs le_rfl (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num [timeScale]) excess_half).trans
  norm_num [timeScale]

theorem core_one (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) :
    tail 6400 (reduced N s) ≤ 1/1000*timeScale := by
  apply (beyond hN hs (by norm_num : 3200 ≤ 6400) zero_le_one
    (by norm_num [timeScale]) excess_one).trans
  norm_num [timeScale]

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Local approximations respecting the two symmetries -/

namespace JW
variable {N : ℕ} [NeZero N] {x y g : Register N} {i j : ℤ} {m n : ℕ} {D : ℝ}

theorem self_closest (hx : IsSelfAdjoint x) (m : ℕ) :
    ∃ y : Register N, Off 0 m y ∧ IsSelfAdjoint y ∧ ‖y-x‖ ≤ tail m x := by
  obtain ⟨z,hz,e⟩ := closest m x
  let y := (1/2:ℝ) • (z+star z)
  refine ⟨y,?_,?_,?_⟩
  · intro i g hg hi
    have c := hz i g hg hi
    have k := congrArg star c.eq
    rw [star_mul, star_mul,hg.sa] at k
    exact (c.add_right (show Commute g (star z) from k.symm)).smul_right _
  · rw [isSelfAdjoint_iff]
    dsimp [y]
    rw [star_smul,star_trivial,star_add,star_star,add_comm]
  · have f : y-x = (1/2:ℝ) • ((z-x)+star (z-x)) := by
      rw [star_sub,hx.star_eq];unfold y;module
    rw [f,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
    rw [norm_sub_rev] at e
    linarith [norm_add_le (z-x) (star (z-x)),norm_star (z-x)]

theorem even_closest (hx : IsSelfAdjoint x) (ex : EvenOp x) (m : ℕ) :
    ∃ y : Register N, Off 0 m y ∧ IsSelfAdjoint y ∧ EvenOp y ∧ ‖y-x‖ ≤ tail m x := by
  obtain ⟨z,hz,k,e⟩ := self_closest hx m
  refine ⟨avg (parityOp N) z, fun i g hg hi =>
    avg_preserve (Or.inr hg.anti) Pi_norm (hz _ _ hg hi),avg_sa Pi_self k,avg_comm Pi_sq z,?_⟩
  have a : parityOp N*x*parityOp N = x := by rw [ex.eq,mul_assoc,Pi_sq,mul_one]
  have t : avg (parityOp N) z - x = avg (parityOp N) (z-x) := by
    rw [avg,avg,mul_sub,sub_mul,a];module
  rw [t]
  exact (avg_norm Pi_norm _).trans e

open Band

/-- Units are chosen so that the generator is well approximated on a
window of radius reach.  The weight itself varies on a longer scale. -/
def scale : ℝ := 52*reach

theorem scale_pos : 0 < scale := by have := reach_pos;unfold scale;positivity

def weight : Weight where
  w d := (1+(d:ℝ)/scale)^14
  lo d := one_le_pow₀ (by have := scale_pos; simp; positivity)
  mono := by intro i j h;dsimp;have := scale_pos;gcongr
  mul a b := by
    have := scale_pos
    rw [← mul_pow,Nat.cast_add,add_div]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [show 0 ≤ (a:ℝ)/scale*(b/scale) by positivity]

theorem weight_le {m n : ℕ} (hn : 1 ≤ n) (hm : m ≤ n*reach) :
    weight.w m ≤ (53/52:ℝ)^14*(n:ℝ)^14 := by
  change (1+(m:ℝ)/scale)^14 ≤ _
  have := scale_pos
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have l : (m:ℝ) ≤ n*(reach:ℝ) := by exact_mod_cast hm
  have u : (1:ℝ) ≤ n := by exact_mod_cast hn
  have v : (m:ℝ)/scale ≤ (n:ℝ)/52 := by
    rw [div_le_iff₀ this,scale]
    linarith
  linarith

theorem shell_weight {n : ℕ} (hn : 1 ≤ n) :
    weight.w (2*n*reach + 2*n*reach) ≤ ((14/13:ℝ)*n)^14 := by
  have := scale_pos
  change (1+(↑(2*n*reach+2*n*reach):ℝ)/scale)^14 ≤ _
  apply pow_le_pow_left₀ (by positivity)
  have z : (↑(2*n*reach+2*n*reach):ℝ)/scale = (n:ℝ)/13 := by
    rw [div_eq_iff this.ne',scale]
    push_cast
    ring
  linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]

def speed := (12000:ℝ) * timeScale
theorem speed_pos : 0 < speed := by
  have := timeScale_pos;unfold speed;positivity

theorem shell_cost {n : ℕ} (hn : 1 ≤ n) :
    8*(↑(2*n*reach):ℝ)*weight.w (2*n*reach+2*n*reach)*(timeScale/500/(n:ℝ)^16)
    ≤ (1000/(n:ℝ)) * timeScale := by
  have := reach_pos;have := timeScale_pos
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (shell_weight hn) (by positivity)) (by positivity))
  push_cast
  field_simp
  norm_num [reach]

/-- Between radii 3200 and 6400 only the portion of the drive outside the
first half unit of rescaled time contributes appreciably. -/
theorem initial_rate {s : ℝ} (hN : 2 < N) (hs : s ∈ Icc 0 (1/96))
    {y : Register N} (hy : Off 0 reach y) (sy : IsSelfAdjoint y)
    (ey : EvenOp y) (ny : ‖y-reduced N s‖ ≤ timeScale/1000) :
    weight.Rate ((shift N).S y) (10000*timeScale) := by
  obtain ⟨x,hx,sx,ex,dx⟩ := even_closest (reduced_sa hN s) (reduced_even hN s) 3200
  obtain ⟨z,hz,sz,ez,dz⟩ := even_closest (reduced_sa hN s) (reduced_even hN s) 6400
  have ax := dx.trans (core_half hN hs)
  have az := dz.trans (core_one hN hs)
  have nx : ‖x‖ ≤ 238/1000*timeScale := by
    linarith [norm_le_norm_sub_add x (reduced N s),core_norm (N:=N) hN hs.1]
  have nz : ‖z-x‖ ≤ 33/1000*timeScale := by
    have k := norm_sub_le_norm_sub_add_norm_sub z (reduced N s) x
    rw [norm_sub_rev (reduced N s)] at k
    linarith
  have q : ‖y-z‖ ≤ 2/1000*timeScale := by
    have k := norm_sub_le_norm_sub_add_norm_sub y (reduced N s) z
    rw [norm_sub_rev (reduced N s)] at k
    linarith
  have a := Weight.local_rate weight hx ex sx
  have b := Weight.local_rate weight (hz.sub (hx.mono (by decide))) (Commute.sub_right ez ex) (sz.sub sx)
  have c := Weight.local_rate weight (hy.sub (hz.mono (by decide))) (Commute.sub_right ey ez) (sy.sub sz)
  have u := (a.add b).add c
  rw [Shift.S_sub,Shift.S_sub,add_sub_cancel,add_sub_cancel] at u
  apply u.mono
  apply (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left nx (mul_nonneg (by positivity) (weight.pos _).le))
    (mul_le_mul_of_nonneg_left nz (mul_nonneg (by positivity) (weight.pos _).le)))
    (mul_le_mul_of_nonneg_left q (mul_nonneg (by positivity) (weight.pos _).le))).trans
  norm_num [weight,scale,reach,timeScale]

theorem rate_approx {s : ℝ} (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (j : ℕ)
    {y : Register N} (hy : Off 0 (2^j*reach) y) (sy : IsSelfAdjoint y)
    (ey : EvenOp y) (ny : ‖y-reduced N s‖ ≤ timeScale/1000 / ((2:ℝ)^j)^16) :
    weight.Rate ((shift N).S y)
      ((12000-2000/(2:ℝ)^j) * timeScale) := by
  have := timeScale_pos
  have ps := reach_pos
  induction j generalizing y with
  | zero =>
    rw [pow_zero, one_mul] at hy
    rw [pow_zero,one_pow,div_one] at ny
    norm_num
    exact initial_rate hN hs hy sy ey ny
  | succ j ih =>
    let n := 2^j
    have hn : 1 ≤ n := Nat.one_le_pow _ _ (by decide)
    obtain ⟨z,hz,sz,ez,d⟩ := even_closest
      (reduced_sa hN s) (reduced_even hN s) (n*reach)
    have e := reduced_tail hN hs (n*reach)
    have dz : ‖z-reduced N s‖ ≤ timeScale/1000 / ((2:ℝ)^j)^16 := by
      apply (d.trans e).trans
      rw [div_eq_mul_inv _ (((2:ℝ)^j)^16),← inv_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul,le_div_iff₀ (by positivity)]
      push_cast
      unfold n
      push_cast
      linarith
    have e0 := ih hz sz ez dz
    have u : ‖y-z‖ ≤ timeScale/500/(n:ℝ)^16 := by
      apply (norm_sub_le_norm_sub_add_norm_sub _ (reduced N s) _).trans
      rw [norm_sub_rev (reduced N s)]
      have ly : timeScale/1000/((2:ℝ)^(j+1))^16 ≤ timeScale/1000/((2:ℝ)^j)^16 := by
        gcongr <;> norm_num
      apply (add_le_add (ny.trans ly) dz).trans_eq
      unfold n;push_cast; ring
    rw [pow_succ'] at hy
    have e1 := Weight.local_rate weight (hy.sub (hz.mono (by
      rw [mul_assoc]; exact le_mul_of_one_le_left (by omega) (by omega)))) (Commute.sub_right ey ez) (sy.sub sz)
    have b := e0.add (e1.mono ((mul_le_mul_of_nonneg_left u
      (mul_nonneg (by positivity) (weight.pos _).le)).trans (shell_cost hn)))
    rw [Shift.S_sub,add_sub_cancel] at b
    apply b.mono
    rw [pow_succ']
    push_cast
    exact le_of_eq (by ring)

theorem generator_rate {s : ℝ} (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) :
    weight.Rate (generator N s) speed := by
  rw [reduced_sum hN hs.1]
  have v : N ≤ 2^N*reach := Nat.lt_two_pow_self.le.trans
    (le_mul_of_one_le_right (Nat.zero_le _) reach_pos)
  have t := timeScale_pos
  apply (rate_approx hN hs N (Off.full v) (reduced_sa hN s)
    (reduced_even hN s) (by rw [sub_self, norm_zero]; positivity)).mono
  unfold speed
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) t.le

end JW



end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval


namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ}


/-! ### Weighted bounds for translates and their sums -/

namespace Weight.Has
variable {W : Weight} {x y : Register N} {D E : ℝ}

theorem plus (a : W.Has x D) (b : W.Has y E) : W.Has (x+y) (D+E) := by
  refine ⟨(norm_add_le ..).trans (add_le_add a.1 b.1),fun m => ?_⟩
  have h : tail m (x+y) ≤ tail m x + tail m y := by
    simp only [tail,map_add]
    exact norm_add_le ..
  apply (mul_le_mul_of_nonneg_right h (W.pos _).le).trans
  rw [add_mul]
  exact add_le_add (a.2 _) (b.2 _)

theorem minus (a : W.Has x D) (b : W.Has y E) : W.Has (x-y) (D+E) := by
  refine ⟨norm_sub_le_of_le a.1 b.1,fun m => ?_⟩
  have h : tail m (x-y) ≤ tail m x + tail m y := by
    simp only [tail,map_sub]
    exact norm_sub_le ..
  apply (mul_le_mul_of_nonneg_right h (W.pos _).le).trans
  rw [add_mul]
  exact add_le_add (a.2 _) (b.2 _)

theorem scale_by (a : W.Has x D) {c : ℝ} (h : 0 ≤ c) : W.Has (c • x) (c*D) := by
  refine ⟨?_,fun m => ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h]
    exact mul_le_mul_of_nonneg_left a.1 h
  rw [tail_smul h,mul_assoc]
  exact mul_le_mul_of_nonneg_left (a.2 _) h

theorem sum_to {f : ℕ → Register N} {c : ℕ → ℝ} {L : ℕ}
    (a : ∀ i < L, W.Has (f i) (c i)) :
    W.Has (∑ i ∈ Finset.range L, f i) (∑ i ∈ Finset.range L, c i) := by
  induction L with
  | zero =>
    simp only [Finset.sum_range_zero]
    exact ⟨by simp, fun m => by simp [tail]⟩
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    exact (ih (fun i h => a i (by omega))).plus (a n (by omega))

theorem moved_center (a : W.Has x D) {j : ℤ} {n : ℕ} (v : rd N j ≤ n) :
    W.Has ((JW.shift N).t j x) (D*W.w n) := by
  have b := (norm_nonneg _).trans a.1
  have p : ‖(JW.shift N).t j x‖ ≤ D := by rw [Shift.norm_t];exact a.1
  refine ⟨p.trans (le_mul_of_one_le_right b (W.lo _)),fun m => ?_⟩
  by_cases hm : m < n
  · exact mul_le_mul ((tail_norm ..).trans p) (W.mono hm) (W.pos _).le b
  obtain ⟨y,h,e⟩ := closest (m-n) x
  have f : Off 0 m ((JW.shift N).t j y) := interior (h.shift j) (by omega)
  have t : tail m ((JW.shift N).t j x) ≤ tail (m-n) x := by
    apply (tail_le f).trans_eq
    rw [← map_sub,Shift.norm_t,e]
  have k : W.w (m+1) ≤ W.w (m-n+1)*W.w n := by
    apply le_trans _ (W.mul _ _)
    exact W.mono (by omega)
  exact (mul_le_mul t k (W.pos _).le (tail_nn ..)).trans (by
    rw [← mul_assoc];exact mul_le_mul_of_nonneg_right (a.2 _) (W.pos _).le)

end Weight.Has

open Band

theorem low6_length (m : ℕ) :
    (6*(25/4*timeScale)^16 / ((m:ℝ)+1)^16) * 8 ≤
      (1/10:ℝ)*((reach:ℝ)/((m:ℝ)+1))^16 := by
  rw [div_mul_eq_mul_div,div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num [reach,timeScale]) (by positivity)

theorem low6_sharp (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (m : ℕ)
    {x : Register N} (hx : Off 0 2 x) (nx : ‖x‖ ≤ 6) :
    tail m (low (H N s) x) ≤ (1/10:ℝ)*((reach:ℝ)/((m:ℝ)+1))^16 := by
  let a := 6*(25/4*timeScale)^16 / ((m:ℝ)+1)^16
  have v := timeScale_pos
  have e (t : ℝ) : tail m (f t • evolve (H N s) (timeScale*t) x) ≤ a*moment t := by
    rw [tail_smul (f_nn t)]
    have z := evolution_bound hN hs m hx nx (t:=t) (u:=timeScale*t) (by rw [abs_mul,abs_of_pos v])
    apply (mul_le_mul_of_nonneg_left z (f_nn t)).trans
    rw [moment, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left ..) (by decide : 16 ≤ 17))
      (f_nn t)
  apply (tail_int m (low_int (Hself hN s) x)
    (moment_int.const_mul _) e).trans
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left moment_sharp (by positivity)).trans (low6_length m)


theorem low6_weight (hN : 2 < N) {s : ℝ} (hs : s ∈ Icc 0 (1/96))
    {x : Register N} (hx : Off 0 2 x) (nx : ‖x‖ ≤ 6) :
    weight.Has (low (H N s) x) 16 := by
  have h := (low_norm (Hself hN s) x).trans nx
  refine ⟨h.trans (by norm_num),fun m => ?_⟩
  have sp := reach_pos
  rcases le_total (m+1) reach with k|k
  · have e := weight_le (n:=1) (m:=m+1) (by omega) (by simpa)
    exact (mul_le_mul ((tail_norm ..).trans h) e (weight.pos _).le (by norm_num)).trans
      (by norm_num)
  let z := (↑m+1:ℝ)/(reach:ℝ)
  have zp : 1 ≤ z := by
    rw [show z=(↑m+1:ℝ)/(reach:ℝ) from rfl,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast k
  have wf : weight.w (m+1) ≤ (53/52*z)^14 := by
    have := scale_pos
    change (1+(↑(m+1:ℕ):ℝ)/scale)^14 ≤ _
    apply pow_le_pow_left₀ (by positivity)
    rw [Nat.cast_succ,scale,show ((m:ℝ)+1)/(52*(reach:ℝ))=z/52 by dsimp [z];ring]
    linarith
  have u := low6_sharp hN hs m hx nx
  rw [show (reach:ℝ)/((m:ℝ)+1)=z⁻¹ by unfold z;rw [inv_div] ] at u
  apply (mul_le_mul u wf (weight.pos _).le ((tail_nn ..).trans u)).trans
  rw [mul_pow,inv_pow,← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith [pow_le_pow_right₀ zp (by decide : 14 ≤ 16),show 0 ≤ z^14 by positivity]


namespace Taper
variable {L : ℕ}

theorem weight_blend (hN : 2 < N) (hs : s ∈ Icc 0 (1/96))
    {x : Register N} (hx : Off 0 2 x) (nx : ‖x‖ ≤ 6) {c : ℕ → ℝ}
    (p : ∀ i < L, 0 ≤ c i) :
    weight.Has (lowL (Hself hN s) (blend L c x)) ((∑ i ∈ Finset.range L, c i)*(16*weight.w L)) := by
  rw [blend,map_sum,Finset.sum_mul]
  apply Weight.Has.sum_to
  intro i hi
  rw [map_smul]
  apply Weight.Has.scale_by _ (p i hi)
  change weight.Has (low (H N s) ((shift N).t i x)) _
  rw [low_single hN]
  exact (low6_weight hN hs hx nx).moved_center ((rd_abs ..).trans (by omega))

theorem weight_local (hN : 2 < N) (hs : s ∈ Icc 0 (1/96))
    (hL : 2 ≤ L) {v : ℝ} (hv : v ∈ Icc 0 (1/96)) :
    weight.Has (low (H N s) (localH N v L)) (48*weight.w L) := by
  obtain ⟨p,q,e⟩ := bounds hL
  have u := unit_off (show 1 < N by omega) (N:=N) v
  have n : ‖unitSq N v‖ ≤ 6 := (unit_norm hv).trans (by norm_num)
  have a := weight_blend hN hs u n (c:=diagWt L) (L:=L) (fun i _ => sq_nonneg _)
  have b := weight_blend hN hs (cross_off (by omega) v) (cross_norm hv)
    (c:=pairWt L) (L:=L) (fun i hi => mul_nonneg (nn (by omega)) (nn (by omega)))
  have d := (low6_weight hN hs u n).mono
    (show (16:ℝ) ≤ 16*weight.w L from le_mul_of_one_le_right (by norm_num) (weight.lo _))
  change weight.Has (lowL (Hself hN s) _) _
  rw [localH,testSq,map_smul,map_sub,map_add,map_smul]
  apply (((a.plus b).minus (d.scale_by (sub_nonneg.mpr q))).scale_by
    (by positivity : 0 ≤ (2*Bsum L)⁻¹)).mono
  change (2*Bsum L)⁻¹ * (A L * (16*weight.w L) + Bsum L * (16*weight.w L)
    + (A L-Bsum L)*(16*weight.w L)) ≤ _
  have l : (2:ℝ) ≤ L := by exact_mod_cast hL
  have m : 5/(((L:ℝ)+1)^2-4) ≤ 1 := (div_le_iff₀ (by nlinarith)).mpr (by nlinarith)
  have r := mul_le_mul_of_nonneg_right m p.le
  rw [← e,one_mul] at r
  have k := mul_le_mul_of_nonneg_right (show A L ≤ 2*Bsum L by linarith) (weight.pos L).le
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith [mul_pos p (weight.pos L)]

end Taper
end JW

end
end Theory.KitaevStrict
