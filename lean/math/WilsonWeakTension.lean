import math.WilsonTension

/-!
# An upper bound for the string tension at weak coupling

Let P be any infinite-volume limit of the Wilson theory on ℤ^d, d ≥ 3, with a compact gauge group
and a unitary representation of dimension N, with weight exp(-β ∑ (1 - Re tr ρ(plaquette)/N)). Put
l = N²/β and suppose l ≤ 1/4.

* All mean Wilson loops are positive (`Limit.mean_pos`), and a large loop is at least the product
  of the smaller loops that tile it (`Limit.mean_power`).
* So -log(mean)/area converges when both sides of the loop go to infinity, and the limit is the
  infimum over all loops (`Limit.rate_tendsto`). This is the string tension.
* **The string tension is at most e^43 l² exp(22 √(log(1/l)))** (`Limit.tension_le`). So for every
  ε > 0 it is at most a constant times l^(2-ε) (`Limit.tension_power`). No constant depends on
  the group or on N.
* A loop with sides T ≤ r ≤ 1/(8l) has mean at least 1 - 2e^20 e^(9√⌈log₂ T⌉) l r (`Limit.loops`).

`math.WilsonPerimeter` has better bounds without the factor exp(22 √(log(1/l))).
-/

set_option autoImplicit false

namespace Theory.WilsonTension
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCharge
noncomputable section

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  [MeasurableSpace G] (R : Colour G N) (P : Measure (Cell → G))

/-- Minus the logarithm of the mean loop, divided by the area. In Lean log 0 = 0, so a loop with mean 0 has rate 0. -/
def rate (r T : ℕ) : ℝ := -Real.log (mean R P r T) / (r*T)

/-- The string tension: the infimum of the rates of all loops. For 0 < β and N²/β ≤ 1/4 it is also
their limit, by `Limit.rate_tendsto`, and all mean loops are positive. -/
def tension : ℝ := ⨅ p : ℕ × ℕ, rate R P (p.1+1) (p.2+1)

end

/-! ## The choice of the scale -/

/-- For l ≤ 1/4 either the scale J of the block argument exists or the bound is trivial. -/
theorem scale {l : ℝ} (hl : 0 < l) (small : 4*l ≤ 1) :
    (∃ J : ℕ, 4 * l * (2^J : ℕ) ≤ 1 ∧ Real.exp 20 * Real.exp (9*√J) * (l * (2^J : ℕ)) ≤ 1/2 ∧
      2 * (Real.exp 20 * Real.exp (9*√J)) * l / (2^J : ℕ) ≤
        Real.exp 43 * l^2 * Real.exp (22 * √(Real.log (1/l)))) ∨
    16 * l ≤ Real.exp 43 * l^2 * Real.exp (22 * √(Real.log (1/l))) := by
  set x := Real.log (1/l) with hx
  have x0 : 0 ≤ x := Real.log_nonneg (by rw [le_div_iff₀ hl]; linarith only [small,hl])
  have ex : l = Real.exp (-x) := by
    rw [hx,one_div,Real.log_inv,neg_neg,Real.exp_log hl]
  set t := √x with ht
  have t0 : 0 ≤ t := Real.sqrt_nonneg _
  have e1 := Real.add_one_le_exp (1:ℝ)
  have two : (2:ℝ) ≤ Real.exp 1 := by linarith only [e1]
  have p (n : ℕ) : (2:ℝ)^n ≤ Real.exp n := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) two n
  rcases lt_or_ge x (21 + 11*t) with c | c
  · right
    have a : (16:ℝ) ≤ Real.exp 4 := by simpa using (show (16:ℝ) = 2^4 by norm_num) ▸ p 4
    have b : 16 * l ≤ Real.exp 4 * l := mul_le_mul_of_nonneg_right a hl.le
    refine b.trans ?_
    rw [ex,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    linarith only [c,t0]
  left
  set y := x - 21 - 11*t with hy
  have y0 : 0 ≤ y := by linarith only [c]
  have g2 := Real.log_two_gt_d9
  have g0 : 0 < Real.log 2 := by linarith only [g2]
  let J := ⌊y / Real.log 2⌋₊
  have j1 : (J:ℝ) * Real.log 2 ≤ y := by
    rw [← le_div_iff₀ g0]
    exact Nat.floor_le (by positivity)
  have j2 : y < (J+1) * Real.log 2 := by
    rw [← div_lt_iff₀ g0]
    exact Nat.lt_floor_add_one _
  have pw : ((2^J : ℕ) : ℝ) = Real.exp (J * Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
    norm_num
  have root : 9 * √J ≤ 11 * t := by
    have a : (0:ℝ) ≤ J := Nat.cast_nonneg J
    have b : (J:ℝ) ≤ 121/81 * x := by
      have := mul_le_mul_of_nonneg_left g2.le a
      linarith only [this,j1,hy,t0,x0]
    have d : √J ≤ 11/9 * t := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      rw [mul_pow,ht,Real.sq_sqrt x0]
      linarith only [b]
    linarith only [d]
  have up : Real.exp 20 * Real.exp (9*√J) * (l * (2^J : ℕ)) ≤ Real.exp (-1) := by
    rw [pw,ex,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    linarith only [root,j1,hy]
  have half : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (by norm_num) two
  refine ⟨J,?_,up.trans half,?_⟩
  · have a : (2:ℝ) * 4 ≤ Real.exp 20 * Real.exp (9*√J) := by
      have q : (8:ℝ) ≤ Real.exp 3 := by simpa using (show (8:ℝ) = 2^3 by norm_num) ▸ p 3
      have r : Real.exp 3 ≤ Real.exp 20 := Real.exp_le_exp.mpr (by norm_num)
      have s : (1:ℝ) ≤ Real.exp (9*√J) := Real.one_le_exp (by positivity)
      have w := mul_le_mul (q.trans r) s zero_le_one (Real.exp_pos 20).le
      linarith only [w]
    have b := (mul_le_mul_of_nonneg_right a (show 0 ≤ l * ((2^J : ℕ) : ℝ) by positivity)).trans
      (up.trans half)
    linarith only [b]
  have q0 : (0:ℝ) < (2^J : ℕ) := by positivity
  rw [div_le_iff₀ q0]
  have low : Real.exp y ≤ 2 * (2^J : ℕ) := by
    have a := Real.exp_le_exp.mpr j2.le
    rw [add_mul,one_mul,Real.exp_add,Real.exp_log (by norm_num),← pw] at a
    linarith only [a]
  have four : (4:ℝ) ≤ Real.exp 2 := by simpa using (show (4:ℝ) = 2^2 by norm_num) ▸ p 2
  have main : 4 * (Real.exp 20 * Real.exp (9*√J)) * l ≤
      Real.exp 43 * l^2 * Real.exp (22*t) * Real.exp y := by
    have a : 4 * (Real.exp 20 * Real.exp (9*√J)) * l ≤
        Real.exp 2 * (Real.exp 20 * Real.exp (9*√J)) * l :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right four (by positivity)) hl.le
    refine a.trans ?_
    rw [ex,← Real.exp_nat_mul]
    simp only [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    linarith only [root,hy]
  have last := mul_le_mul_of_nonneg_left low
    (show 0 ≤ Real.exp 43 * l^2 * Real.exp (22*t) by positivity)
  linarith only [main,last]

/-! ## Loops in the infinite volume -/

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

theorem mean_mono (h : Limit R ν β P) (hb : 0 ≤ β) {r r' T T' : ℕ} (a : r ≤ r') (b : T ≤ T') :
    mean R P r' T' ≤ mean R P r T := by
  refine ((mean_form h hb r').antitone (mean_le h r') b).trans ?_
  rw [h.mean_symm r',h.mean_symm r]
  exact (mean_form h hb T).antitone (mean_le h T) a

/-- **A large loop is at least the product of the smaller loops that tile it.** -/
theorem _root_.Theory.WilsonVacuum.Limit.mean_power (h : Limit R ν β P) (hb : 0 ≤ β)
    (r T m n : ℕ) : mean R P r T^(m*n) ≤ mean R P (m*r) (n*T) := by
  have a := (mean_form h hb r).power (mean_zero h r) n T
  have b := (mean_form h hb (n*T)).power (mean_zero h _) m r
  rw [h.mean_symm (n*T),h.mean_symm (n*T)] at b
  rw [mul_comm m n,pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg ((mean_form h hb r).nonneg T) n) a m).trans b

/-- At weak coupling all mean loops are positive. -/
theorem _root_.Theory.WilsonVacuum.Limit.mean_pos (h : Limit R ν β P) (hb : 0 < β)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) (r T : ℕ) : 0 < mean R P r T := by
  have a := lack_one h hb 1 (by simpa using small)
  have e := Real.exp_one_lt_d9
  have l0 : 0 ≤ (Fintype.card N : ℝ)^2/β := by positivity
  have p : 0 < mean R P 1 1 := by
    have m := mul_le_mul_of_nonneg_right e.le l0
    rw [lack,Nat.cast_one,mul_one] at a
    linarith only [a,m,small,l0]
  have b := h.mean_power hb.le 1 1 r T
  rw [mul_one,mul_one] at b
  exact (pow_pos p _).trans_le b

theorem rate_nonneg (h : Limit R ν β P) (hb : 0 ≤ β) (r T : ℕ) : 0 ≤ rate R P r T :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos ((mean_form h hb r).nonneg T) (mean_le h r T)))
    (by positivity)

theorem tension_rate (h : Limit R ν β P) (hb : 0 ≤ β) {r T : ℕ} (hr : 1 ≤ r) (hT : 1 ≤ T) :
    tension R P ≤ rate R P r T := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hT
  exact ciInf_le (f := fun p : ℕ × ℕ => rate R P (p.1+1) (p.2+1))
    ⟨0,by rintro _ ⟨p,rfl⟩; exact rate_nonneg h hb _ _⟩ (i,j)

theorem tension_nonneg (h : Limit R ν β P) (hb : 0 ≤ β) : 0 ≤ tension R P :=
  le_ciInf fun _ => rate_nonneg h hb _ _

/-- The rate of a loop bounds the rates of all large loops. -/
theorem rate_le (h : Limit R ν β P) (hb : 0 < β) (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1)
    {r T n m : ℕ} (hr : 1 ≤ r) (hT : 1 ≤ T) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    rate R P n m ≤ (1 + r/n) * (1 + T/m) * rate R P r T := by
  have r0 : (0:ℝ) < r := by exact_mod_cast hr
  have T0 : (0:ℝ) < T := by exact_mod_cast hT
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have cover {k a : ℕ} (ha : 1 ≤ a) : k ≤ (k/a+1)*a ∧ (((k/a+1 : ℕ) : ℝ)) ≤ (k + a)/a := by
    have d := Nat.div_add_mod k a
    have l := Nat.mod_lt k ha
    have e : (k/a+1)*a = a*(k/a) + a := by ring
    refine ⟨by omega,?_⟩
    rw [le_div_iff₀ (by exact_mod_cast ha)]
    have : (k/a+1)*a ≤ k + a := by omega
    exact_mod_cast this
  obtain ⟨a1,a2⟩ := cover (k := n) hr
  obtain ⟨b1,b2⟩ := cover (k := m) hT
  have p := h.mean_pos hb small
  have w := (h.mean_power hb.le r T (n/r+1) (m/T+1)).trans (mean_mono h hb.le a1 b1)
  have g := Real.log_le_log (pow_pos (p r T) _) w
  rw [Real.log_pow] at g
  have L0 : 0 ≤ -Real.log (mean R P r T) :=
    neg_nonneg.mpr (Real.log_nonpos (p r T).le (mean_le h r T))
  have q : (((n/r+1)*(m/T+1) : ℕ) : ℝ) ≤ (n+r)/r * ((m+T)/T) := by
    rw [Nat.cast_mul]
    exact mul_le_mul a2 b2 (Nat.cast_nonneg _) (by positivity)
  have z := mul_le_mul_of_nonneg_right q L0
  rw [rate,rate,div_le_iff₀ (by positivity)]
  have e : (1 + (r:ℝ)/n) * (1 + T/m) * (-Real.log (mean R P r T) / (r*T)) * (n*m) =
      (n+r)/r * ((m+T)/T) * -Real.log (mean R P r T) := by
    field_simp
  rw [e]
  linarith only [g,z]

/-- **The string tension is the limit of the rates of large loops.** -/
theorem _root_.Theory.WilsonVacuum.Limit.rate_tendsto (h : Limit R ν β P) (hb : 0 < β)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) :
    Tendsto (fun p : ℕ × ℕ => rate R P p.1 p.2) (atTop ×ˢ atTop) (𝓝 (tension R P)) := by
  have big : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, 1 ≤ p.1 ∧ 1 ≤ p.2 :=
    (tendsto_fst.eventually (eventually_ge_atTop 1)).and
      (tendsto_snd.eventually (eventually_ge_atTop 1))
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩
  · filter_upwards [big] with p hp
    exact ha.trans_le (tension_rate h hb.le hp.1 hp.2)
  obtain ⟨⟨i,j⟩,hq⟩ := exists_lt_of_ciInf_lt ha
  have one (c : ℕ) : Tendsto (fun n : ℕ => 1 + (c:ℝ)/n) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (c:ℝ)).const_add 1
  have t : Tendsto (fun p : ℕ × ℕ => (1 + ((i+1 : ℕ):ℝ)/p.1) * (1 + ((j+1 : ℕ):ℝ)/p.2) *
      rate R P (i+1) (j+1)) (atTop ×ˢ atTop) (𝓝 (1 * 1 * rate R P (i+1) (j+1))) :=
    (((one (i+1)).comp tendsto_fst).mul ((one (j+1)).comp tendsto_snd)).mul_const _
  rw [one_mul,one_mul] at t
  filter_upwards [big,t.eventually_lt_const hq] with p hp l
  exact (rate_le h hb small (by omega) (by omega) hp.1 hp.2).trans_lt l

/-- **The upper bound for the string tension.** It holds in every infinite-volume limit, for every
compact gauge group and all l = N²/β ≤ 1/4. -/
theorem _root_.Theory.WilsonVacuum.Limit.tension_le (h : Limit R ν β P) (hb : 0 < β)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) :
    tension R P ≤ Real.exp 43 * ((Fintype.card N : ℝ)^2/β)^2 *
      Real.exp (22 * √(Real.log (1/((Fintype.card N : ℝ)^2/β)))) := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have l0 : 0 < (Fintype.card N : ℝ)^2/β := by positivity
  rcases scale l0 small with ⟨J,s1,s2,s3⟩ | s
  · have a := WilsonScaleStep.area (h.loss hb) s1 s2
    rw [lack,sub_sub_cancel] at a
    exact (tension_rate h hb.le Nat.one_le_two_pow Nat.one_le_two_pow).trans (a.trans s3)
  refine (tension_rate h hb.le le_rfl le_rfl).trans (le_trans ?_ s)
  have a := lack_one h hb 1 (by simpa using small)
  have e := Real.exp_one_lt_d9
  have p := h.mean_pos hb small 1 1
  have m := mul_le_mul_of_nonneg_right e.le l0.le
  rw [lack,Nat.cast_one,mul_one] at a
  have q := Real.one_sub_inv_le_log_of_pos p
  have low : (1:ℝ)/4 ≤ mean R P 1 1 := by linarith only [a,m,small]
  have inv : (mean R P 1 1)⁻¹ - 1 ≤ 4 * (1 - mean R P 1 1) := by
    rw [← sub_nonneg]
    have i : 4 * (1 - mean R P 1 1) - ((mean R P 1 1)⁻¹ - 1) =
        (1 - mean R P 1 1) * (4 * mean R P 1 1 - 1) / mean R P 1 1 := by
      field_simp
    rw [i]
    exact div_nonneg (mul_nonneg (by linarith only [mean_le h 1 1]) (by linarith only [low])) p.le
  rw [rate,Nat.cast_one,mul_one,div_one]
  linarith only [q,inv,a,m,l0]

/-- For every ε > 0 the string tension is at most a constant times l^(2-ε). The constant depends
only on ε. -/
theorem _root_.Theory.WilsonVacuum.Limit.tension_power (h : Limit R ν β P) (hb : 0 < β)
    (small : 4 * ((Fintype.card N : ℝ)^2/β) ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    tension R P ≤ Real.exp (43 + 121/ε) * ((Fintype.card N : ℝ)^2/β)^(2-ε) := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have l0 : 0 < (Fintype.card N : ℝ)^2/β := by positivity
  refine (h.tension_le hb small).trans ?_
  set l := (Fintype.card N : ℝ)^2/β
  have x0 : 0 ≤ Real.log (1/l) := Real.log_nonneg (by
    rw [le_div_iff₀ l0]; linarith only [small,l0])
  have e : Real.log l = -Real.log (1/l) := by rw [one_div,Real.log_inv,neg_neg]
  have q : 22 * √(Real.log (1/l)) ≤ 121/ε + ε * Real.log (1/l) := by
    have s := Real.sq_sqrt x0
    have t := sq_nonneg (11 - ε * √(Real.log (1/l)))
    rw [← sub_nonneg]
    have i : 121/ε + ε * Real.log (1/l) - 22 * √(Real.log (1/l)) =
        (11 - ε * √(Real.log (1/l)))^2/ε := by
      nth_rw 1 [← s]
      field_simp
      ring
    rw [i]
    positivity
  have w : l^2 = Real.exp (2 * Real.log l) := by
    rw [two_mul,Real.exp_add,Real.exp_log l0,sq]
  rw [w,Real.rpow_def_of_pos l0,← Real.exp_add,← Real.exp_add,← Real.exp_add,e]
  exact Real.exp_le_exp.mpr (by linarith only [q])

/-- **The bound for all loops with sides T ≤ r ≤ 1/(8l).** -/
theorem _root_.Theory.WilsonVacuum.Limit.loops (h : Limit R ν β P) (hb : 0 < β) {r T : ℕ}
    (hr : 1 ≤ r) (hT : T ≤ r) (small : 8 * ((Fintype.card N : ℝ)^2/β) * r ≤ 1) :
    1 - mean R P r T ≤ 2 * (Real.exp 20 * Real.exp (9*√(Nat.clog 2 T))) *
      ((Fintype.card N : ℝ)^2/β * r) := by
  set l := (Fintype.card N : ℝ)^2/β with hl
  have l0 : 0 ≤ l := by positivity
  set J := Nat.clog 2 T
  have a : T ≤ 2^J := Nat.le_pow_clog (by norm_num) T
  have b : 2^J ≤ 2*r := by
    rcases Nat.lt_or_ge T 2 with c | c
    · have : J = 0 := Nat.clog_of_right_le_one (by omega) 2
      rw [this]
      omega
    have d := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := T) (by omega)
    have e : 0 < J := Nat.clog_pos (by norm_num) c
    have f : 2^J = 2 * 2^(J-1) := by
      rw [← pow_succ',Nat.sub_add_cancel e]
    have g : 2^(J-1) < T := d
    omega
  let M := max r (2^J)
  have m2 : M ≤ 2*r := max_le (by omega) b
  have m3 : (M:ℝ) ≤ 2*r := by exact_mod_cast m2
  have m4 := mul_le_mul_of_nonneg_left m3 l0
  have k := WilsonScaleStep.loss (h.loss hb) (J := J) (R := M) (le_max_right _ _) (by
    linarith only [m4,small])
  have w := mean_mono h hb.le (le_max_left r (2^J)) a
  have z := mul_le_mul_of_nonneg_left m4 (show 0 ≤ Real.exp 20 * Real.exp (9*√J) by positivity)
  rw [lack] at k
  linarith only [k,w,z]

end

end
end Theory.WilsonTension
