import math.KitaevFlow
import physics.KitaevFilter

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

open Band

/-! ### Spatial tails at the reduced norm -/

namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ}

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
