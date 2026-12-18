import math.WilsonInvariant

/-!
# Two-sided exponential estimates from a radial Laplacian ratio

At any positive distance the measured ratio supplies an upper bound on
the asymptotic rate, including when the latter vanishes.
-/

set_option autoImplicit false

namespace Theory.WilsonInvariant.Data
noncomputable section
open Set Filter Real Topology

variable (A : Data) {s t m : ℝ}

/-- A weighted first-order expression for comparison with a fixed m. -/
def barrier (n : ℕ) (k m r : ℝ) := r^n * exp (-m*r) * (A.X r - (m+k/r)*A.Y r)

theorem barrier_diff (p : 0 < t) (n : ℕ) (k m : ℝ) (h : (n:ℝ)+k = 7) :
    HasDerivAt (A.barrier n k m)
      (t^n * exp (-m*t) *
        ((m^2 + (2*k-7)*m/t + k*(k-6)/t^2)*A.Y t - A.L t)) t := by
  have e : HasDerivAt (fun r : ℝ => r^n) ((7-k)*t^n/t) t := by
    convert (hasDerivAt_id' t).pow n using 1 <;> try rfl
    rw [show 7-k = n by linarith]
    cases n with
    | zero => simp
    | succ n => rw [pow_succ,Nat.succ_sub_one]; field_simp
  have d := ((hasDerivAt_const t k).div (hasDerivAt_id' t) p.ne').const_add m
  convert (e.mul ((hasDerivAt_id' t).const_mul (-m)).exp).mul
    ((A.dx t p).sub (d.mul (A.dy t p))) using 1 <;> try rfl
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.div_apply]
  field_simp
  ring

theorem weighted_bound (p : 0 < t) (q : t ≤ s) :
    s^7 * A.X s ≤ t^7 * A.X t :=
  weighted A.dx A.subharmonic p (p.trans_le q) q

theorem vanishing_x : Tendsto (fun r => r*A.X r) atTop (𝓝 0) := by
  have j := (tendsto_const_nhds (x:=A.X 1)).div_atTop
    (tendsto_pow_atTop (α:=ℝ) (by decide : (6:ℕ) ≠ 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds j ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r p using mul_nonneg p.le (A.down r p)
  filter_upwards [eventually_ge_atTop 1] with r b
  have p := zero_lt_one.trans_le b
  rw [le_div_iff₀ (by positivity : 0 < r^6)]
  have w := A.weighted_bound zero_lt_one b
  linarith only [w]

theorem cap (p : 0 < t) (a : A.localMass t ≤ m) :
    A.X t ≤ (m+6/t)*A.Y t := by
  have q := (A.mass_nonneg t).trans a
  have f : MonotoneOn (A.barrier 1 6 m) (Ici t) := by
    apply rising_from (fun r b => A.barrier_diff (p.trans_le b) 1 6 m (by norm_num))
    intro r b
    have c := p.trans_le b
    refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
    rw [← A.mass_eq c]
    apply mul_le_mul_of_nonneg_right _ (A.pos r c).le
    have u := pow_le_pow_left₀ (A.mass_nonneg r) ((A.mass_anti p c b).trans a) 2
    norm_num
    exact le_add_of_le_of_nonneg u (by positivity)
  have u : A.barrier 1 6 m t ≤ 0 := by
    apply ge_of_tendsto A.vanishing_x
    filter_upwards [eventually_ge_atTop t] with r b
    apply (f (mem_Ici.mpr le_rfl) b b).trans
    have c := p.trans_le b
    rw [barrier,pow_one,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ c.le
    apply (mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg
      (by positivity) (A.pos r c).le)) (exp_pos _).le).trans
    exact mul_le_of_le_one_left (A.down r c) (exp_le_one_iff.mpr (by nlinarith))
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right u (by positivity : 0 < t^1*exp (-m*t)))

theorem floor (p : 0 < t) (q : 0 < m) (a : m ≤ A.rate) :
    (m+3/t)*A.Y t ≤ A.X t := by
  have f : AntitoneOn (A.barrier 4 3 m) (Ici t) := by
    apply falling_from (fun r b => A.barrier_diff (p.trans_le b) 4 3 m (by norm_num))
    intro r b
    have c := p.trans_le b
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ?_)
    rw [← A.mass_eq c]
    apply mul_le_mul_of_nonneg_right _ (A.pos r c).le
    have u := pow_le_pow_left₀ q.le (a.trans (A.rate_le c)) 2
    norm_num
    rw [neg_div,neg_div]
    linarith only [u,show 0 ≤ m/r by positivity,show 0 ≤ 9/r^2 by positivity]
  have u : 0 ≤ A.barrier 4 3 m t := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((4:ℕ):ℝ) m q).mul_const
      (-((m+3/t)*A.Y t))
    simp only [rpow_natCast,zero_mul] at h
    apply le_of_tendsto h
    filter_upwards [eventually_ge_atTop t] with r b
    apply le_trans _ (f (mem_Ici.mpr le_rfl) b b)
    have c := p.trans_le b
    have v : A.Y r ≤ A.Y t :=
      WilsonRadial.decreasing (d:=fun z => -A.X z) A.dy
        (fun z hz => neg_nonpos.mpr (A.down _ hz)) p c b
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ r^4*exp (-m*r))
    have k := mul_le_mul (add_le_add_right (div_le_div_of_nonneg_left
      (by norm_num : (0:ℝ) ≤ 3) p b) m) v (A.pos r c).le (by positivity)
    linarith only [k,A.down r c]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right u (by positivity : 0 < t^4*exp (-m*t)))


theorem slope_bound (p : 0 < t) :
    A.rate ≤ A.X t / A.Y t ∧ A.X t / A.Y t ≤ A.localMass t + 6/t := by
  rw [le_div_iff₀ (A.pos t p),div_le_iff₀ (A.pos t p)]
  refine ⟨?_,A.cap p le_rfl⟩
  rcases A.rate_nonneg.eq_or_lt with e|e
  · rw [← e,zero_mul]; exact A.down _ p
  apply le_trans _ (A.floor p e le_rfl)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (A.pos _ p).le

theorem slope_limit : Tendsto (fun t => A.X t / A.Y t) atTop (𝓝 A.rate) := by
  have a := A.rate_limit.add ((tendsto_const_nhds (x:=(6:ℝ))).div_atTop tendsto_id)
  rw [add_zero] at a
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a
    ((eventually_gt_atTop 0).mono fun _ p => (A.slope_bound p).1)
    ((eventually_gt_atTop 0).mono fun _ p => (A.slope_bound p).2)

def comparison (n : ℕ) (m r : ℝ) := r^n * exp (m*r) * A.Y r

theorem comparison_diff (p : 0 < t) (n : ℕ) (m : ℝ) :
    HasDerivAt (A.comparison n m)
      (t^n * exp (m*t) * ((m+n/t)*A.Y t - A.X t)) t := by
  have e : HasDerivAt (fun r : ℝ => r^n) ((n:ℝ)*t^n/t) t := by
    convert (hasDerivAt_id' t).pow n using 1 <;> try rfl
    cases n with
    | zero => simp
    | succ n => rw [pow_succ,Nat.succ_sub_one]; field_simp
  convert (e.fun_mul ((hasDerivAt_id' t).const_mul m).exp).fun_mul
    (A.dy t p) using 1 <;> try rfl
  field_simp
  ring

theorem lower (p : 0 < t) (b : t ≤ s) (a : A.localMass t ≤ m) :
    A.comparison 6 m t ≤ A.comparison 6 m s := by
  have h : MonotoneOn (A.comparison 6 m) (Ici t) := by
    apply rising_from (fun r c => A.comparison_diff (p.trans_le c) 6 m)
    intro r c
    norm_num
    have q := p.trans_le c
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (A.cap q ((A.mass_anti p q c).trans a)))
  exact h (mem_Ici.mpr le_rfl) b b

theorem upper (p : 0 < t) (b : t ≤ s) (q : 0 < m) (a : m ≤ A.rate) :
    A.comparison 3 m s ≤ A.comparison 3 m t := by
  have h : AntitoneOn (A.comparison 3 m) (Ici t) := by
    apply falling_from (fun r c => A.comparison_diff (p.trans_le c) 3 m)
    intro r c
    norm_num
    have u := p.trans_le c
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (A.floor u q a))
  exact h (mem_Ici.mpr le_rfl) b b


theorem exponential (q : 0 < m) (a : m ≤ A.rate) (p : 1 ≤ t) :
    A.Y t ≤ (exp m * A.Y 1) * exp (-m*t) := by
  have b := A.upper zero_lt_one p q a
  simp only [comparison,one_pow,one_mul,mul_one] at b
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  rw [mul_assoc] at b
  exact (le_mul_of_one_le_left (mul_nonneg (exp_pos _).le
    (A.pos _ (zero_lt_one.trans_le p)).le) (one_le_pow₀ p)).trans b

theorem lower_exponential (q : A.rate < m) (C : ℝ) :
    ∀ᶠ t in atTop, C * exp (-m*t) < A.Y t := by
  obtain ⟨w,a,b⟩ := exists_between q
  obtain ⟨s,h,p⟩ := ((A.rate_limit.eventually (gt_mem_nhds a)).and
    (eventually_gt_atTop 0)).exists
  have k := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((6:ℕ):ℝ)
    (m-w) (sub_pos.mpr b)).mul_const C
  simp only [rpow_natCast,zero_mul] at k
  have v : 0 < A.comparison 6 w s := mul_pos (by positivity) (A.pos _ p)
  filter_upwards [eventually_ge_atTop s,k.eventually (gt_mem_nhds v)] with t c d
  have u := p.trans_le c
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ t^6 * exp (w*t))
  apply lt_of_lt_of_le _ (A.lower p c (le_of_lt h))
  rw [show t^6 * exp (w*t) * (C * exp (-m*t)) = t^6 * exp (-(m-w)*t) * C by
    rw [show -(m-w)*t = w*t + -m*t by ring,exp_add]
    ring]
  exact d

theorem criterion (q : 0 < m) :
    m ≤ A.rate ↔ ∃ C : ℝ, ∃ᶠ t in atTop, A.Y t ≤ C * exp (-m*t) := by
  constructor
  · intro h
    exact ⟨_,((eventually_ge_atTop 1).mono fun _ p => A.exponential q h p).frequently⟩
  rintro ⟨C,h⟩
  by_contra! a
  obtain ⟨_,i,j⟩ := (h.and_eventually (A.lower_exponential a C)).exists
  exact j.not_ge i


end
end Theory.WilsonInvariant.Data
