import math.WilsonProfile

/-!
# The spatial stress profile on the square-root scale

At time r, take the squared spatial distance divided by r to a finite
limit d. The centered response, relative to its axial value, tends to
an explicit function of the product of d and the limiting mass.
-/

set_option autoImplicit false

namespace Theory.WilsonInvariant.Data
noncomputable section
open Set Filter Topology Real WilsonLaplace WilsonLaplace.Quartic

variable (A : Data) {r u : ℝ}

theorem log_ratio (p : 0 < r) (q : r ≤ u) :
    ∃ w, r ≤ w ∧ log (A.Y u / A.Y r) = -(A.X w / A.Y w) * (u-r) := by
  rw [log_div (A.pos u (p.trans_le q)).ne' (A.pos r p).ne']
  rcases q.eq_or_lt with h|h
  · exact ⟨r,le_rfl,by rw [h]; ring⟩
  have j (x : ℝ) (b : 0 < x) :
      HasDerivAt (fun y => log (A.Y y)) (-(A.X x / A.Y x)) x := by
    rw [← neg_div]
    exact (A.dy x b).log (A.pos x b).ne'
  obtain ⟨w,s,v⟩ := exists_hasDerivAt_eq_slope _ (fun x => -(A.X x / A.Y x)) h
    (fun x b => (j x (p.trans_le b.1)).continuousAt.continuousWithinAt)
    (fun x b => j x (p.trans b.1))
  exact ⟨w,s.1.le,((eq_div_iff (sub_pos.mpr h).ne').mp v).symm⟩

variable {T R S : ℕ → ℝ} {d : ℝ}

theorem radial_ratio (a : Tendsto T atTop atTop) (b : ∀ᶠ n in atTop, T n ≤ R n)
    (c : Tendsto (fun n => R n - T n) atTop (𝓝 d)) :
    Tendsto (fun n => A.Y (R n) / A.Y (T n)) atTop (𝓝 (exp (-A.rate*d))) := by
  have j (n : ℕ) : ∃ w, 0 < T n ∧ T n ≤ R n → T n ≤ w ∧
      log (A.Y (R n) / A.Y (T n)) = -(A.X w / A.Y w) * (R n-T n) := by
    by_cases q : 0 < T n ∧ T n ≤ R n
    · obtain ⟨w,v⟩ := A.log_ratio q.1 q.2
      exact ⟨w,fun _ => v⟩
    exact ⟨0,fun p => (q p).elim⟩
  choose w hw using j
  have p := (a.eventually (eventually_gt_atTop 0)).and b
  have z := tendsto_atTop_mono' atTop (p.mono fun n e => (hw n e).1) a
  apply ((Real.continuous_exp.tendsto _).comp ((A.slope_limit.comp z).neg.mul c)).congr'
  filter_upwards [p] with n e
  dsimp only [Function.comp_apply]
  rw [← (hw n e).2,exp_log (div_pos (A.pos _ (e.1.trans_le e.2)) (A.pos _ e.1))]

theorem step_ratio (a : Tendsto T atTop atTop) {k : ℝ} (p : 0 ≤ k) :
    Tendsto (fun n => A.Y (T n+k) / A.Y (T n)) atTop (𝓝 (exp (-A.rate*k))) :=
  A.radial_ratio a (Eventually.of_forall fun _ => le_add_of_nonneg_right p)
    (by simp only [add_sub_cancel_left]; exact tendsto_const_nhds)

/-- The angular polynomial and the contribution from radial decay. -/
def shape (z : ℝ) := (1 - 2*z/3 + z^2/15) * exp (-z/2)

def factor (r q : ℝ) :=
  1 - 2/3 * (q/r) * (A.X r/A.Y r) +
    (q/r)^2/15 * (A.localMass r ^ 2 + 8*(A.X r/A.Y r)/r)

theorem factor_limit (a : Tendsto R atTop atTop)
    (b : Tendsto (fun n => S n / R n) atTop (𝓝 d)) :
    Tendsto (fun n => A.factor (R n) (S n)) atTop
      (𝓝 (1 - 2*(A.rate*d)/3 + (A.rate*d)^2/15)) := by
  have x := A.slope_limit.comp a
  have m := A.rate_limit.comp a
  have z := ((tendsto_const_nhds (x:=(1:ℝ))).sub
    ((b.const_mul (2/3)).mul x)).add
    (((b.pow 2).div_const 15).mul ((m.pow 2).add ((x.const_mul 8).div_atTop a)))
  rw [show 1 - 2/3*d*A.rate + d^2/15*(A.rate^2+0) =
    1 - 2*(A.rate*d)/3 + (A.rate*d)^2/15 by ring] at z
  exact z

theorem radius_limits (a : Tendsto T atTop atTop)
    (b : Tendsto (fun n => S n / T n) atTop (𝓝 d))
    (e : ∀ᶠ n in atTop, 0 < T n ∧ T n ≤ R n ∧ R n ^ 2 = T n ^ 2 + S n) :
    Tendsto (fun n => R n - T n) atTop (𝓝 (d/2)) ∧
      Tendsto (fun n => S n / R n) atTop (𝓝 d) := by
  have z := ((b.div_atTop a).const_add 1).sqrt
  rw [add_zero,sqrt_one] at z
  have k : Tendsto (fun n => R n / T n) atTop (𝓝 1) := by
    apply z.congr'
    filter_upwards [e] with n p
    rw [← sqrt_sq (div_nonneg (p.1.le.trans p.2.1) p.1.le),div_pow,p.2.2]
    congr 1
    have := p.1
    field_simp
  constructor
  · have u := b.div (k.add_const 1) (by norm_num)
    rw [one_add_one_eq_two] at u
    apply u.congr'
    filter_upwards [e] with n p
    have := p.1
    have l := p.1.trans_le p.2.1
    simp only [Pi.div_apply]
    field_simp
    linarith only [p.2.2]
  have u := b.div k one_ne_zero
  rw [div_one] at u
  apply u.congr'
  filter_upwards [e] with n p
  exact div_div_div_cancel_right₀ p.1.ne' _ _

/-- The geometric change of radius and the angular factor contribute
separately to the limiting response. -/
theorem diffusion (a : Tendsto T atTop atTop)
    (b : Tendsto (fun n => S n / T n) atTop (𝓝 d))
    (e : ∀ᶠ n in atTop, 0 < T n ∧ T n ≤ R n ∧ R n ^ 2 = T n ^ 2 + S n) :
    Tendsto (fun n => A.Y (R n) * A.factor (R n) (S n) / A.Y (T n))
      atTop (𝓝 (shape (A.rate*d))) := by
  obtain ⟨k,j⟩ := radius_limits a b e
  have f := e.mono fun _ p => p.2.1
  have l := (A.factor_limit (tendsto_atTop_mono' atTop f a) j).mul (A.radial_ratio a f k)
  rw [show -A.rate*(d/2) = -(A.rate*d)/2 by ring] at l
  apply l.congr
  intro n
  rw [← mul_div_assoc,mul_comm]

end
end Theory.WilsonInvariant.Data

namespace Theory.WilsonLaplace.Quartic
noncomputable section
open Filter Topology Set WilsonJet WilsonAxes WilsonInvariant WilsonInvariant.Data Real

variable {t : Index} {F : V → ℝ} {P : Index → V → ℝ} {b : ℝ}
  (h : Balance t F P) (a : PositiveTime t F)
  (m : AntitoneOn (value t F) (Ioi 0)) (l : Tendsto (value t F) atTop (𝓝 b))
  (u : ∀ r, 0 < r → b < value t F r)

local notation "A" => system h a m l u

theorem centered (w : Covariant t F) {x : V} (p : x ∈ above t) :
    F x - b = (A).Y ‖x‖ * (A).factor ‖x‖ (space t x) := by
  have v := norm_pos p
  have c := second_system h a m l u v
  have d : D t F (spine t ‖x‖) = -(A).X ‖x‖ := (neg_neg _).symm
  have e : value t F ‖x‖ = (A).Y ‖x‖ + b := (sub_add_cancel _ _).symm
  have j := (A).mass_eq v
  have f := (A).pos _ v
  rw [profile_eq w h p,← show (A).second ‖x‖ = D t (D t F) (spine t ‖x‖) from c,
    d,e,Data.second,← j,Data.factor]
  field_simp
  ring

theorem spatial_limit (w : Covariant t F) {T : ℕ → ℝ} {z : ℕ → V} {d : ℝ}
    (g : Tendsto T atTop atTop) (v : ∀ᶠ n in atTop, z n t = T n)
    (k : Tendsto (fun n => space t (z n) / T n) atTop (𝓝 d)) :
    Tendsto (fun n => (F (z n)-b)/(A).Y (T n)) atTop (𝓝 (shape ((A).rate*d))) := by
  have j := (g.eventually (eventually_gt_atTop 0)).and v
  have e : ∀ᶠ n in atTop, 0 < T n ∧ T n ≤ ‖z n‖ ∧ ‖z n‖^2 = T n^2 + space t (z n) := by
    filter_upwards [j] with n p
    have q := space_nonneg t (z n)
    rw [space,p.2] at q
    refine ⟨p.1,(sq_le_sq₀ p.1.le (norm_nonneg _)).mp (sub_nonneg.mp q),?_⟩
    rw [space,p.2]; ring
  apply ((A).diffusion g k e).congr'
  filter_upwards [j] with n p
  have y : z n ∈ above t := show 0 < z n t by rw [p.2]; exact p.1
  rw [centered h a m l u w y]

theorem shifted_limit (w : Covariant t F) {T S : ℕ → ℝ} {d : ℝ}
    (g : Tendsto T atTop atTop) (k : Tendsto (fun n => S n ^ 2 / T n) atTop (𝓝 d))
    {i : Index} (e : i ∈ side t) {j : ℝ} (p : 0 ≤ j) :
    Tendsto (fun n => (F (point t i (T n+j) (S n))-b)/(A).Y (T n)) atTop
      (𝓝 (shape ((A).rate*d) * exp (-(A).rate*j))) := by
  have q := tendsto_atTop_add_const_right _ j g
  have y : Tendsto (fun n => space t (point t i (T n+j) (S n)) / (T n+j)) atTop (𝓝 d) := by
    have f := k.div (((tendsto_const_nhds (x:=j)).div_atTop g).const_add 1)
      (show (1:ℝ)+0 ≠ 0 by norm_num)
    rw [add_zero,div_one] at f
    apply f.congr'
    filter_upwards [g.eventually (eventually_gt_atTop 0)] with n b
    rw [Pi.div_apply,point_space e]
    field_simp
  have r := spatial_limit h a m l u w q (Eventually.of_forall fun _ => point_time e _ _) y
  apply (r.mul ((A).step_ratio g p)).congr'
  filter_upwards [q.eventually (eventually_gt_atTop 0)] with n c
  exact div_mul_div_cancel₀ ((A).pos _ c).ne'

theorem increment_point (t i : Index) (F : V → ℝ) (r s b : ℝ) :
    increment t F (point t i r s) =
      (F (point t i r s)-b) - 2*(F (point t i (r+1) s)-b) +
      (F (point t i (r+2) s)-b) := by
  have v (u : ℝ) : point t i u s + axis t = point t i (u+1) s := by
    rw [point,point,spine,spine,add_smul,one_smul,add_right_comm]
  simp only [increment,forward,v,show r+1+1 = r+2 by ring]
  ring

theorem increment_scaled (w : Covariant t F) {T S : ℕ → ℝ} {d : ℝ}
    (g : Tendsto T atTop atTop) (k : Tendsto (fun n => S n ^ 2 / T n) atTop (𝓝 d))
    {i : Index} (e : i ∈ side t) :
    Tendsto (fun n => increment t F (point t i (T n) (S n)) / (A).Y (T n)) atTop
      (𝓝 (shape ((A).rate*d) * (1-exp (-(A).rate))^2)) := by
  have v (j : ℝ) (p : 0 ≤ j) := shifted_limit h a m l u w g k e p
  have y := ((v 0 le_rfl).sub ((v 1 zero_le_one).const_mul 2)).add (v 2 (by norm_num))
  simp only [add_zero,mul_zero,exp_zero,mul_one] at y
  rw [show -(A).rate*2 = -(A).rate + -(A).rate by ring,exp_add] at y
  convert y using 2
  · rw [increment_point t i F _ _ b,add_div,sub_div,mul_div_assoc]
  · ring

theorem increment_limit (w : Covariant t F) {T S : ℕ → ℝ} {d : ℝ}
    (g : Tendsto T atTop atTop) (k : Tendsto (fun n => S n ^ 2 / T n) atTop (𝓝 d))
    {i : Index} (e : i ∈ side t) (p : 0 < (A).rate) :
    Tendsto (fun n => increment t F (point t i (T n) (S n)) / change (A).Y (T n))
      atTop (𝓝 (shape ((A).rate*d))) := by
  have q : (1-exp (-(A).rate))^2 ≠ 0 :=
    pow_ne_zero _ (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos p))).ne'
  have z := increment_scaled h a m l u w (S:=fun _ => 0) g
    (tendsto_const_nhds.div_atTop g) e
  have j : shape ((A).rate*0) = 1 := by norm_num [shape]
  rw [j,one_mul] at z
  have r := (increment_scaled h a m l u w g k e).div z q
  rw [mul_div_cancel_right₀ _ q] at r
  apply r.congr'
  filter_upwards [g.eventually (eventually_gt_atTop 0)] with n v
  rw [Pi.div_apply,div_div_div_cancel_right₀ ((A).pos _ v).ne',
    show point t i (T n) 0 = spine t (T n) by simp [point],
    show increment t F (spine t (T n)) = _ from increment_system h a m l u (T n)]

theorem increment_same (w : Covariant t F) {i j : Index}
    (e : i ∈ side t) (f : j ∈ side t) {s z : ℝ} (a : s^2 = z^2)
    {r : ℝ} (p : 0 < r) :
    increment t F (point t i r s) = increment t F (point t j r z) := by
  have y (v : ℝ) (q : 0 < v) : F (point t i v s) = F (point t j v z) := by
    have b : 0 < ‖point t j v z‖ := norm_pos (across_above f q z)
    apply same w (norm_pos_iff.mp b)
    · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [point_norm e,point_norm f,a]
    exact (point_time f v z).trans (point_time e v s).symm
  rw [increment_point t i F _ _ 0,increment_point t j F _ _ 0,y _ p,y (r+1) (by positivity),
    y (r+2) (by positivity)]

theorem transverse_eq (w : Covariant t F) {i : Index} (e : i ∈ side t)
    {r : ℝ} (p : 0 < r) (s : ℝ) :
    transverse t (increment t F) r s =
      6*(change (A).Y r - increment t F (point t i r s)) := by
  have f (j : Index) (v : j ∈ side t) :
      loss (across t j (increment t F) r) s =
        2*(change (A).Y r - increment t F (point t i r s)) := by
    have d : across t j (increment t F) r 0 = change (A).Y r := by
      rw [across,zero_smul,add_zero]
      exact increment_system h a m l u r
    unfold loss
    rw [d]
    change 2*_ - increment t F (point t j r s) - increment t F (point t j r (-s)) = _
    rw [increment_same w v e rfl p,increment_same w v e (neg_sq s) p]
    ring
  rw [transverse,Finset.sum_congr rfl f,Finset.sum_const,card_side,nsmul_eq_mul]
  push_cast
  ring

end
end Theory.WilsonLaplace.Quartic
