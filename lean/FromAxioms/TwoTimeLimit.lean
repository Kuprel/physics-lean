import FromAxioms.HeatInsertions

/-!
# Transferring errors from two positive Euclidean gaps to a complex tube

The holomorphic curve rotates both times at different angular speeds.
Its left edge stays on the Euclidean quadrant. Hadamard interpolation
transfers rapid convergence there to locally uniform convergence
throughout the product of two lower half-planes.
-/
namespace FromAxioms.TwoTimeLimit
open Complex Complex.HadamardThreeLines Filter Topology Metric
open HeatInsertions (tube open_tube)
noncomputable section

def euclidean (s r : ℝ) : ℂ × ℂ := (-(s:ℂ)*I,-(r:ℂ)*I)

def sector (a : ℝ) (z : ℂ) := z.im < 0 ∧ |(z*I).arg| < Real.pi/2*a
def inside (a : ℝ) (z : ℂ × ℂ) := sector a z.1 ∧ sector a z.2

def ray (a : ℝ) (z w : ℂ) :=
  -((‖z*I‖:ℂ) * exp ((((z*I).arg/a:ℝ):ℂ)*w*I))*I

def path (a : ℝ) (z : ℂ × ℂ) (w : ℂ) := (ray a z.1 w,ray a z.2 w)

variable {a : ℝ} {z w : ℂ}

theorem reaches (p : 0 < a) (z : ℂ) : ray a z a = z := by
  rw [ray,← ofReal_mul,div_mul_cancel₀ _ p.ne',norm_mul_exp_arg_mul_I,neg_mul,
    mul_assoc,I_mul_I,mul_neg_one,neg_neg]

theorem left_edge (a : ℝ) (z : ℂ) (h : w.re = 0) :
    ∃ s : ℝ, 0 ≤ s ∧ ray a z w = -(s:ℂ)*I := by
  let y := (z*I).arg/a
  have e : (y:ℂ)*w*I = ((-(y*w.im):ℝ):ℂ) := by
    apply Complex.ext <;> simp [h]
  refine ⟨‖z*I‖*Real.exp (-(y*w.im)),by positivity,?_⟩
  change -((‖z*I‖:ℂ)*exp ((y:ℂ)*w*I))*I = _
  rw [e,ofReal_mul,ofReal_exp]

theorem below (p : 0 < a) (u : sector a z) (h : w ∈ verticalClosedStrip 0 1) :
    ray a z w ∈ HeatBoundary.lower := by
  have n : z ≠ 0 := fun e => u.1.ne (by simp [e])
  have d : 0 < ‖z*I‖ := norm_pos_iff.mpr (mul_ne_zero n I_ne_zero)
  let y := (z*I).arg/a
  have c : |y| < Real.pi/2 := by
    unfold y
    rw [abs_div,abs_of_pos p,div_lt_iff₀ p]
    exact u.2
  have v : |y*w.re| < Real.pi/2 := by
    rw [abs_mul,abs_of_nonneg h.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) h.2).trans_lt c
  have t := Real.cos_pos_of_mem_Ioo (abs_lt.mp v)
  change (-((‖z*I‖:ℂ)*exp ((y:ℂ)*w*I))*I).im < 0
  simpa only [mul_I_im,neg_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,exp_re] using
    (neg_neg_of_pos (mul_pos d (mul_pos (Real.exp_pos (((y:ℂ)*w*I).re)) t)))

theorem eventually_sector (h : sector a z) : ∀ᶠ w in 𝓝 z, sector a w := by
  have r : z*I ∈ slitPlane := Or.inl (by rw [mul_I_re]; exact neg_pos.mpr h.1)
  have c : ContinuousAt (fun w : ℂ => |(w*I).arg|) z :=
    ((Complex.continuousAt_arg r).comp (f := fun t : ℂ => t*I) (continuousAt_id.mul_const I)).abs
  exact (continuous_im.continuousAt.eventually (gt_mem_nhds h.1)).and
    (c.eventually (gt_mem_nhds h.2))

theorem neighborhood {z : ℂ × ℂ} (h : z ∈ tube) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ᶠ w in 𝓝 z, inside a w := by
  have u (b : ℂ) (p : b.im < 0) : |(b*I).arg| < Real.pi/2 :=
    abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [mul_I_re]; exact neg_pos.mpr p))
  obtain ⟨m,d,e⟩ := exists_between (max_lt (u z.1 h.1) (u z.2 h.2))
  have k : 0 < Real.pi/2 := half_pos Real.pi_pos
  have q := (abs_nonneg _).trans_lt (lt_of_le_of_lt (le_max_left _ _) d)
  let a := m/(Real.pi/2)
  have l : Real.pi/2*a = m := mul_div_cancel₀ _ k.ne'
  have s : inside a z := by
    unfold inside sector
    rw [l]
    exact ⟨⟨h.1,(le_max_left _ _).trans_lt d⟩,⟨h.2,(le_max_right _ _).trans_lt d⟩⟩
  exact ⟨a,div_pos q k,(div_lt_one k).mpr e,
    (continuous_fst.continuousAt.eventually (eventually_sector s.1)).and
      (continuous_snd.continuousAt.eventually (eventually_sector s.2))⟩

theorem interpolate {f : ℂ × ℂ → ℂ} {A B : ℝ}
    (h : DifferentiableOn ℂ f tube) (c : Continuous f)
    (b : ∀ x, ‖f x‖ ≤ B) (l : ∀ s r : ℝ, 0 ≤ s → 0 ≤ r → ‖f (euclidean s r)‖ ≤ A)
    (p : 0 < a) (q : a < 1) {z : ℂ × ℂ} (v : inside a z) :
    ‖f z‖ ≤ A ^ (1-a) * B ^ a := by
  let g := f ∘ path a z
  have d : Differentiable ℂ (path a z) := by unfold path ray; fun_prop
  have u : DifferentiableOn ℂ g (verticalStrip 0 1) :=
    h.comp d.differentiableOn (fun w hw => by
      have k : w ∈ verticalClosedStrip 0 1 :=
        Set.Ioo_subset_Icc_self (show w.re ∈ Set.Ioo (0:ℝ) 1 from hw)
      exact ⟨below p v.1 k,below p v.2 k⟩)
  have i := norm_le_interp_of_mem_verticalClosedStrip₀₁' g (z := a)
    (show (a:ℂ).re ∈ Set.Icc (0:ℝ) 1 from ⟨p.le,q.le⟩)
    ⟨u,(c.comp d.continuous).continuousOn⟩
    (show BddAbove ((norm ∘ g) '' verticalClosedStrip 0 1) from
      ⟨B,by rintro _ ⟨w,_,rfl⟩; exact b _⟩)
    (a := A) (b := B) (by
      intro w hw
      obtain ⟨s,hs,e⟩ := left_edge a z.1 (show w.re = 0 from hw)
      obtain ⟨r,hr,m⟩ := left_edge a z.2 (show w.re = 0 from hw)
      simp only [g,Function.comp_apply,path,e,m]
      exact l s r hs hr) (fun w _ => b _)
  simpa only [g,Function.comp_apply,path,reaches p,Prod.mk.eta,ofReal_re] using i

theorem interpolate_bound {A B R : ℝ} {k : ℕ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hr : 1 ≤ R) (hk : a+1 ≤ k*(1-a)) :
    (A/R^k)^(1-a) * (B*R)^a ≤ A^(1-a)*B^a/R := by
  have p := zero_lt_one.trans_le hr
  have q := Real.rpow_le_rpow_of_exponent_le hr hk
  rw [Real.rpow_add p,Real.rpow_one,Real.rpow_natCast_mul p.le] at q
  rw [Real.div_rpow ha (pow_nonneg p.le _),Real.mul_rpow hb p.le,
    div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) p]
  linarith only [mul_le_mul_of_nonneg_left q
    (show 0 ≤ A^(1-a)*B^a from mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _))]

def height (n : ℕ) : ℝ := 2^n
theorem height_ge (n : ℕ) : 1 ≤ height n := one_le_pow₀ (by norm_num)
theorem height_pos (n : ℕ) : 0 < height n := zero_lt_one.trans_le (height_ge n)
theorem height_succ (n : ℕ) : height (n+1) = height n * 2 := pow_succ _ _

structure Approx (F : ℕ → ℂ × ℂ → ℂ) (G : ℝ → ℝ → ℂ) : Prop where
  analytic : ∀ n, DifferentiableOn ℂ (F n) tube
  continuous : ∀ n, Continuous (F n)
  growth : ∃ B : ℝ, 0 ≤ B ∧ ∀ n z, ‖F n z‖ ≤ B*height n
  rapid : ∀ k : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ n s r, 0 ≤ s → 0 ≤ r →
    ‖F n (euclidean s r) - G s r‖ ≤ A / height n ^ k

variable {F : ℕ → ℂ × ℂ → ℂ} {G : ℝ → ℝ → ℂ}

def delta (F : ℕ → ℂ × ℂ → ℂ) (n : ℕ) (z : ℂ × ℂ) := F (n+1) z - F n z

theorem delta_bound (h : Approx F G) (p : 0 < a) (q : a < 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n z, inside a z → ‖delta F n z‖ ≤ D / height n := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((a+1)/(1-a))
  obtain ⟨A,u,v⟩ := h.rapid k
  obtain ⟨B,b,l⟩ := h.growth
  have x := (div_lt_iff₀ (sub_pos.mpr q)).mp hk
  refine ⟨(A+A)^(1-a)*(3*B)^a,by positivity,fun n z hz => ?_⟩
  have r := height_pos n
  refine le_trans ?_ (interpolate_bound (add_nonneg u u) (by positivity : 0 ≤ 3*B)
    (height_ge n) x.le)
  refine interpolate ((h.analytic _).sub (h.analytic _)) ((h.continuous _).sub
    (h.continuous _)) ?_ ?_ p q hz
  · intro w
    have g := l (n+1) w
    rw [height_succ] at g
    exact (norm_sub_le _ _).trans (by linarith only [g,l n w])
  intro s t hs ht
  have m := v (n+1) s t hs ht
  have j : height n ≤ height (n+1) := by rw [height_succ]; linarith only [r]
  have e := m.trans (div_le_div_of_nonneg_left u (pow_pos r k) (pow_le_pow_left₀ r.le j k))
  rw [add_div]
  change ‖F (n+1) (euclidean s t) - F n (euclidean s t)‖ ≤ _
  rw [← sub_sub_sub_cancel_right (F (n+1) (euclidean s t)) (F n (euclidean s t)) (G s t)]
  exact (norm_sub_le _ _).trans (add_le_add e (v n s t hs ht))

def value (F : ℕ → ℂ × ℂ → ℂ) (z : ℂ × ℂ) :=
  F 0 z + ∑' n, delta F n z

theorem geometric (D : ℝ) : Summable fun n => D / height n := by
  simpa only [height,div_eq_mul_inv,one_mul,inv_pow] using summable_geometric_two.mul_left D

theorem converges (h : Approx F G) {z : ℂ × ℂ} (hz : z ∈ tube) :
    Tendsto (fun n => F n z) atTop (𝓝 (value F z)) := by
  obtain ⟨a,p,q,u⟩ := neighborhood hz
  obtain ⟨D,_,v⟩ := delta_bound h p q
  have k : Summable fun n => delta F n z :=
    (geometric D).of_norm_bounded fun n => v n z u.self_of_nhds
  refine ((k.hasSum.tendsto_sum_nat).const_add (F 0 z)).congr fun n => ?_
  unfold delta
  rw [Finset.sum_range_sub (fun i => F i z),add_sub_cancel]

theorem analytic (h : Approx F G) : DifferentiableOn ℂ (value F) tube := by
  intro z hz
  obtain ⟨a,p,q,u⟩ := neighborhood hz
  obtain ⟨D,_,v⟩ := delta_bound h p q
  obtain ⟨r,hr,w⟩ := Metric.eventually_nhds_iff_ball.mp u
  have b : ball z r ⊆ tube := fun x hx => ⟨(w x hx).1.1,(w x hx).2.1⟩
  have m (n : ℕ) : DifferentiableOn ℂ (delta F n) tube := (h.analytic _).sub (h.analytic _)
  let d := r/2
  have e : 0 < d := half_pos hr
  have i : ball z d ⊆ ball z r := ball_subset_ball (half_le_self hr.le)
  have k : Summable fun n => delta F n z :=
    (geometric D).of_norm_bounded fun n => v n z u.self_of_nhds
  have g (n : ℕ) (x : ℂ × ℂ) (hx : x ∈ ball z d) :
      ‖fderiv ℂ (delta F n) x‖ ≤ (D/height n + D/height n)/d := by
    have y : ball x d ⊆ ball z r := ball_subset_ball'
      (le_trans (add_le_add le_rfl (le_of_lt (mem_ball.mp hx))) (add_halves r).le)
    apply Complex.norm_fderiv_le_div_of_mapsTo_ball ((m n).mono (y.trans b)) _ e
    intro t ht
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (v n t (w t (y ht))) (v n x (w x (i hx))))
  have f := hasFDerivAt_tsum_of_isPreconnected
    (((geometric D).add (geometric D)).div_const d) isOpen_ball
    (convex_ball z d).isPreconnected
    (fun n x hx => ((m n).differentiableAt (open_tube.mem_nhds (b (i hx)))).hasFDerivAt)
    g (mem_ball_self e) k (mem_ball_self e)
  exact (h.analytic 0 z hz).add f.differentiableAt.differentiableWithinAt

theorem euclidean_limit (h : Approx F G) (s r : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    Tendsto (fun n => F n (euclidean s r)) atTop (𝓝 (G s r)) := by
  obtain ⟨D,_,v⟩ := h.rapid 1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun n => norm_nonneg _) _
    ((tendsto_const_nhds (x := D)).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)))
  intro n
  simpa only [pow_one,height] using v n s r hs hr

theorem reconstruction (h : Approx F G) :
    DifferentiableOn ℂ (value F) tube ∧
    (∀ z ∈ tube, Tendsto (fun n => F n z) atTop (𝓝 (value F z))) ∧
    ∀ s r : ℝ, 0 < s → 0 < r → value F (euclidean s r) = G s r := by
  refine ⟨analytic h,fun _ hz => converges h hz,fun s r hs hr => ?_⟩
  have z : euclidean s r ∈ tube := by simp [euclidean,tube,HeatBoundary.lower,hs,hr]
  exact tendsto_nhds_unique (converges h z) (euclidean_limit h s r hs.le hr.le)

end
end FromAxioms.TwoTimeLimit
