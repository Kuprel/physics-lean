import CheckStrongCrossing

/-!
# Spatial second differences in a zero-rate limit

Write L(s) for the loss of the reflected signal after translation.
At late times of small decay rate some integer d far beyond any
fixed multiple of √t must have L(2d) very close to 4 L(d). The
integer grid is exact on every cutoff in the Wilson trajectory.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory Set Filter Topology Real
noncomputable section
open YangMills WilsonLaplace WilsonInvariant WilsonAxes WilsonInvariant.Data
open WilsonForms WilsonForms.Combo

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {i : Axis} {n : ℕ} {D s q : ℝ}

def sideLoss (i : Axis) (n : ℕ) (s : ℝ) := M.level n - M.offAxis i n s

theorem side_zero (i : Axis) (n : ℕ) : M.offAxis i n 0 = M.level n := by
  rw [offAxis,Quartic.point,zero_smul,add_zero,← M.level_eq]
  exact increment_system M.data.density_balance M.data.density_positive M.data.density_anti
    M.density_limit (fun _ p => M.density_above p) _

theorem side_even (a : i ∈ side timeAxis) (n : ℕ) (s : ℝ) :
    M.offAxis i n (-s) = M.offAxis i n s :=
  Quartic.increment_same M.covariant_density a a (neg_sq s) (stamp_pos _)

/-- Apply reflection positivity to the vector with weights 1, -2, 1
at the three spatial points 0, x and y. -/
theorem loss_triangle (a : i ∈ side timeAxis) (n : ℕ) (x y : ℝ) :
    M.sideLoss i n y ≤ 2*M.sideLoss i n x + 2*M.sideLoss i n (y-x) := by
  let t := stamp n
  let F := WilsonLaplace.increment timeAxis M.data.density
  let z := fun r : ℝ => (⟨_,across_above a (half_pos (stamp_pos n)) r⟩ : above timeAxis)
  have e (r s : ℝ) : F (mirror timeAxis (z r).val + (z s).val) = M.offAxis i n (s-r) := by
    have b : spine timeAxis (t/2) + spine timeAxis (t/2) = spine timeAxis t := by
      rw [spine,← add_smul,add_halves,spine]
    apply congrArg F
    change mirror timeAxis (spine timeAxis (t/2) + r • axis i) +
      (spine timeAxis (t/2) + s • axis i) = spine timeAxis t + (s-r) • axis i
    rw [map_add,map_smul,mirror_spine,mirror_side a,smul_neg,sub_smul]
    rw [add_add_add_comm,b]; abel
  have u : PositiveTime timeAxis F := increment_pos M.data.density_positive
  have h := u (sub (sub (atom (z 0)) 2 (atom (z x))) (-1) (atom (z y)))
  simp only [left,right,atom_pair,e,sub_zero,zero_sub,sub_self,M.side_even a,
    show x-y = -(y-x) by ring,M.side_zero] at h
  unfold sideLoss
  linarith only [h]

theorem sideLoss_nonneg (a : i ∈ side timeAxis) (n : ℕ) (s : ℝ) :
    0 ≤ M.sideLoss i n s := by
  have u := M.loss_triangle a n s 0
  rw [sideLoss,M.side_zero,sub_self,zero_sub,sideLoss,sideLoss,M.side_even a] at u
  unfold sideLoss
  linarith only [u]

theorem sideLoss_upper (a : i ∈ side timeAxis) (n : ℕ) {s : ℝ} (p : 0 ≤ s) :
    M.sideLoss i n s ≤ s^2/stamp n * M.bendRate (stamp n) * (2*M.level n) := by
  have u := stamp_pos n
  have v := M.level_pos n
  have l := M.loss_le_coefficient n p
  rw [M.spatialLoss_eq a] at l
  have d : 16/(stamp n+1) ≤ 3*M.bendRate (stamp n) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [M.bendRate_floor u,M.bendRate_pos u]
  have b : M.widthCoefficient n ≤ 12*M.bendRate (stamp n) := by
    linarith only [(M.coefficient_bounds n).2,(M.slope_bracket n).2,d,M.bendRate_pos u]
  unfold sideLoss
  field_simp
  linarith only [l,mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ s^2*M.level n)]

def DoublingBound (i : Axis) (D q : ℝ) (n : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → D*stamp n ≤ (d:ℝ)^2 → 2*(d:ℝ) ≤ stamp n+2 →
    M.sideLoss i n (2*d) ≤ q*M.sideLoss i n d

theorem dyadic_loss (w : M.DoublingBound i D q n) (v : 0 ≤ q)
    {d : ℕ} (p : 0 < d) (e : D*stamp n ≤ (d:ℝ)^2)
    {k : ℕ} (h : (2:ℝ)^k*d ≤ stamp n+2) :
    M.sideLoss i n (2^k*d) ≤ q^k*M.sideLoss i n d := by
  induction k with
  | zero => simp
  | succ k ih =>
    have j : (d:ℝ) ≤ 2^k*d :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    rw [pow_succ',mul_assoc] at h ⊢
    have g := w (2^k*d) (by positivity) (by
      push_cast; exact e.trans (pow_le_pow_left₀ (by positivity) j 2)) (by push_cast; exact h)
    push_cast at g
    rw [pow_succ' q,mul_assoc q]
    have o : 0 ≤ (2:ℝ)^k*d := by positivity
    exact g.trans (mul_le_mul_of_nonneg_left (ih (by linarith only [h,o])) v)


theorem dyadic_threshold (a : i ∈ side timeAxis) (p : 0 < D) (v : 0 ≤ q)
    {k : ℕ} (ck : (q/4)^k < 1/100)
    (h : M.energyRate < 3/(20*4^k*D)) :
    ∃ᶠ n in atTop, ¬M.DoublingBound i D q n := by
  let L := (2:ℝ)^k
  have l : 0 < L := by unfold L; positivity
  have z : L^2 = (4:ℝ)^k := by rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,mul_comm,pow_mul]
  have g : 100*q^k < L^2 := by
    rw [div_pow,← z,div_lt_iff₀ (by positivity)] at ck
    linarith only [ck]
  have y := M.bendRate_limit
  have j : M.energyRate < (3/5)/(4*L^2*D) := by
    rw [z]
    convert h using 1
    ring
  have m : 0 < 1/(100*L^2) := by positivity
  refine ((M.stable_often.and_eventually ((stamp_limit.eventually
    (eventually_ge_atTop 100)).and ((y.eventually (gt_mem_nhds j)).and
    ((y.div_atTop stamp_limit).eventually (gt_mem_nhds m)))))).mono ?_
  rintro n ⟨stable,t,r,u⟩ w
  obtain ⟨s,hs,⟨f,o⟩,neg⟩ := M.strong_at a t stable
  have lt := hs.1
  have T := stamp_pos n
  have V := M.level_pos n
  have R := M.bendRate_pos T
  have ds : 4*L^2*D*stamp n < s^2 := by
    rw [← lt_div_iff₀ T]
    apply lt_of_mul_lt_mul_right _ R.le
    exact lt_trans (by linarith only [(lt_div_iff₀ (by positivity)).mp r]) f
  let d := ⌊s/L⌋₊
  have dx : L*d ≤ s := by
    rw [mul_comm]
    exact (le_div_iff₀ l).mp (Nat.floor_le (by positivity))
  have dy : s < L*((d:ℝ)+1) := by
    rw [mul_comm]
    exact (div_lt_iff₀ l).mp (Nat.lt_floor_add_one _)
  have dd : 0 < d := by
    by_contra! e
    have i : (d:ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero e
    rw [i,zero_add,mul_one] at dy
    have B := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lt.le dy.le 2)
      (div_pos R T).le
    rw [div_mul_eq_mul_div,mul_comm (s^2),← div_mul_eq_mul_div] at f
    linarith only [B,f,(lt_div_iff₀ (by positivity)).mp u]
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast dd
  have A : D*stamp n ≤ (d:ℝ)^2 := by
    have B : s ≤ 2*L*d := by linarith only [dy,mul_le_mul_of_nonneg_left d1 l.le]
    apply le_of_mul_le_mul_left _ (show 0 < 4*L^2 by positivity)
    linarith only [ds,pow_le_pow_left₀ lt.le B 2]
  have small : ∀ x : ℝ, 0 ≤ x → x ≤ d → M.sideLoss i n x * L^2 ≤ 24 * M.level n := by
    intro x e j
    have F := pow_le_pow_left₀ (mul_nonneg l.le e)
      ((mul_le_mul_of_nonneg_left j l.le).trans dx) 2
    apply le_trans (mul_le_mul_of_nonneg_right (M.sideLoss_upper a n e) (sq_nonneg L))
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ T]
    rw [div_mul_eq_mul_div,div_lt_iff₀ T] at o
    linarith only [mul_le_mul_of_nonneg_right F (mul_pos R V).le,
      mul_lt_mul_of_pos_right o V]
  have B := M.dyadic_loss w v dd A (k:=k) (dx.trans hs.2.le)
  have C : M.sideLoss i n (L*d) ≤ M.level n / 4 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos l)
    have W := mul_le_mul_of_nonneg_left (small d (by positivity) le_rfl) (pow_nonneg v k)
    change M.sideLoss i n (L*d) ≤ _ at B
    linarith only [mul_le_mul_of_nonneg_right B (sq_nonneg L),W,mul_lt_mul_of_pos_right g V,
      mul_nonneg (pow_nonneg v k) V.le]
  have J : M.sideLoss i n (s-L*d) ≤ M.level n/4 := by
    have U := M.sideLoss_upper a n (sub_nonneg.mpr dx)
    have F : s-L*d < L := by linarith only [dy]
    have K := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr dx) F.le 2)
      (div_pos R T).le
    rw [div_mul_eq_mul_div,mul_comm ((s-L*d)^2),← div_mul_eq_mul_div] at U
    have X := mul_le_mul_of_nonneg_right K V.le
    linarith only [U,X,mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).mp u) V,V]
  have Y := M.loss_triangle a n (L*d) s
  have N : M.level n < M.sideLoss i n s := by unfold sideLoss; linarith only [neg,V]
  linarith only [Y,C,J,N]

theorem dyadic_obstruction (a : i ∈ side timeAxis) (h : M.energyRate = 0)
    (p : 0 < D) (v : 0 ≤ q) (b : q < 4) :
    ∃ᶠ n in atTop, ¬M.DoublingBound i D q n := by
  have c := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ q/4 by positivity)
    (show q/4 < 1 by linarith)
  obtain ⟨k,ck⟩ := (c.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/100))).exists
  exact M.dyadic_threshold a p v ck (by rw [h]; positivity)

theorem lower_of_doubling (a : i ∈ side timeAxis) (p : 0 < D) (v : 0 ≤ q)
    {k : ℕ} (ck : (q/4)^k < 1/100) (h : ∀ᶠ n in atTop, M.DoublingBound i D q n) :
    3/(20*4^k*D) ≤ M.energyRate :=
  le_of_not_gt fun w => M.dyadic_threshold a p v ck w (h.mono fun _ u => not_not.mpr u)

theorem rate_of_doubling (a : i ∈ side timeAxis) (p : 0 < D) (v : 0 ≤ q) (b : q < 4)
    (h : ∀ᶠ n in atTop, M.DoublingBound i D q n) : 0 < M.energyRate :=
  M.energyRate_nonneg.lt_of_ne fun e =>
    (M.dyadic_obstruction a e.symm p v b) (h.mono fun _ u => not_not.mpr u)

end MatchedModel
end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.loss_triangle
#print axioms WilsonPublicCheck.MatchedModel.dyadic_obstruction
#print axioms WilsonPublicCheck.MatchedModel.lower_of_doubling
#print axioms WilsonPublicCheck.MatchedModel.rate_of_doubling
