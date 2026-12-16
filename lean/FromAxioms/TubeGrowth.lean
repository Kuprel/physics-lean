import FromAxioms.TwoTimeLimit

/-!
# Polynomial control up to both real edges

Use the order of the Euclidean error as a free parameter in the
three-lines argument. Near the boundary the required order grows
inversely with the angular margin. A moment estimate of degree d
then costs at most the inverse d-th power of this margin.
-/
namespace FromAxioms.TubeGrowth
open TwoTimeLimit HeatInsertions Filter Topology
noncomputable section

def cost (M : ℝ) (d k : ℕ) := Real.sqrt ((M*(k+1:ℝ))^(d*(k+1)))

def Estimate (F : ℕ → ℂ × ℂ → ℂ) (G : ℝ → ℝ → ℂ) (d : ℕ) : Prop :=
  ∃ C M : ℝ, 1 ≤ C ∧ 1 ≤ M ∧ ∀ (k n : ℕ) (s r : ℝ), 0 ≤ s → 0 ≤ r →
    ‖F n (euclidean s r) - G s r‖ ≤ C*cost M d k / height n ^ k

variable {a M C B : ℝ} {d k : ℕ}

theorem order (p : 1/2 ≤ a) (q : a < 1) :
    ∃ k : ℕ, a+1/2 ≤ k*(1-a) ∧ (k+1:ℝ)*(1-a) ≤ 2 := by
  have r := sub_pos.mpr q
  have t : 0 ≤ a+1/2 := by linarith
  let b := (a+1/2)/(1-a)
  have h := (div_le_iff₀ r).mp (Nat.le_ceil b)
  have j := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (show 0 ≤ b by unfold b; positivity)) r
  unfold b at j
  rw [add_mul,div_mul_cancel₀ _ r.ne'] at j
  exact ⟨_,h,by linarith only [j,p]⟩

theorem expense (m : 1 ≤ M) (q : a < 1) (u : (k+1:ℝ)*(1-a) ≤ 2) :
    cost M d k ^ (1-a) * (1-a)^d ≤ (2*M)^d := by
  have h : 1 ≤ M*(k+1:ℝ) := one_le_mul_of_one_le_of_one_le m (by simp)
  have t := zero_le_one.trans h
  have r := sub_pos.mpr q
  rw [cost,Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul t,← Real.rpow_mul t]
  calc
    _ ≤ (M*(k+1:ℝ))^(d:ℝ) * (1-a)^d := by
      refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h ?_) (by positivity)
      push_cast
      linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) d)]
    _ ≤ _ := by
      rw [Real.rpow_natCast,← mul_pow,mul_assoc,mul_comm (2:ℝ)]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left u (by linarith)) d

def ratio : ℝ := (2 ^ (1/2:ℝ))⁻¹

theorem series : Summable (fun n : ℕ => ratio^n) :=
  summable_geometric_of_lt_one (by unfold ratio; positivity)
    (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num)))

theorem interpolate_cost (c : 1 ≤ C) (b : 1 ≤ B) (m : 1 ≤ M) (p : 1/2 ≤ a) (q : a < 1)
    (l : a+1/2 ≤ k*(1-a)) (u : (k+1:ℝ)*(1-a) ≤ 2) (n : ℕ) :
    (C*cost M d k / height n ^ k)^(1-a) * (B*height n)^a * (1-a)^d ≤
      C*B*(2*M)^d * ratio^n := by
  have r := sub_pos.mpr q
  have hr := height_pos n
  have x : 0 ≤ cost M d k := Real.sqrt_nonneg _
  have y : 0 ≤ a := by linarith
  have t : height n ^ a / (height n ^ k) ^ (1-a) ≤ ratio^n := by
    have j := Real.rpow_le_rpow_of_exponent_le (height_ge n) l
    rw [Real.rpow_add hr,Real.rpow_natCast_mul hr.le,height,← Real.rpow_natCast_mul
      (by norm_num : (0:ℝ) ≤ 2) n (1/2),mul_comm (n:ℝ),Real.rpow_mul_natCast
      (by norm_num : (0:ℝ) ≤ 2)] at j
    rw [ratio,inv_pow,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact j
  have c' := Real.rpow_le_rpow_of_exponent_le c (show 1-a ≤ 1 by linarith)
  have b' := Real.rpow_le_rpow_of_exponent_le b q.le
  rw [Real.rpow_one] at c' b'
  rw [Real.div_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) x,
    Real.mul_rpow (by positivity) hr.le]
  calc
    _ = C^(1-a)*B^a*(cost M d k ^ (1-a) * (1-a)^d) *
        (height n ^ a / (height n ^ k) ^ (1-a)) := by ring
    _ ≤ _ := by gcongr; exact expense m q u

variable {F : ℕ → ℂ × ℂ → ℂ} {G : ℝ → ℝ → ℂ}

theorem increments (h : Approx F G) (e : Estimate F G d) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ a : ℝ, 1/2 ≤ a → a < 1 → ∀ n z, inside a z →
      ‖delta F n z‖ * (1-a)^d ≤ D*ratio^n := by
  obtain ⟨C,M,c,m,v⟩ := e
  obtain ⟨B,b,w⟩ := h.growth
  refine ⟨(C+C)*(1+3*B)*(2*M)^d,by positivity,fun a p q n z hz => ?_⟩
  obtain ⟨k,l,u⟩ := order p q
  have r := sub_pos.mpr q
  have g := height_pos n
  have f : 0 ≤ cost M d k := Real.sqrt_nonneg _
  refine le_trans ?_ (interpolate_cost (by linarith only [c] : 1 ≤ C+C)
    (by linarith only [b] : 1 ≤ 1+3*B) m p q l u n)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine interpolate ((h.analytic _).sub (h.analytic _)) ((h.continuous _).sub
    (h.continuous _)) ?_ ?_ (by linarith) q hz
  · intro y
    have j := w (n+1) y
    rw [height_succ] at j
    exact (norm_sub_le _ _).trans (by linarith only [j,w n y,g])
  intro s t hs ht
  have j : height n ≤ height (n+1) := by rw [height_succ]; linarith only [g]
  have y := (v k (n+1) s t hs ht).trans (div_le_div_of_nonneg_left (by positivity)
    (pow_pos g k) (pow_le_pow_left₀ g.le j k))
  rw [add_mul,add_div]
  change ‖F (n+1) (euclidean s t) - F n (euclidean s t)‖ ≤ _
  rw [← sub_sub_sub_cancel_right (F (n+1) (euclidean s t)) (F n (euclidean s t)) (G s t)]
  exact (norm_sub_le _ _).trans (add_le_add y (v k n s t hs ht))

theorem angular (h : Approx F G) (e : Estimate F G d) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ a : ℝ, 1/2 ≤ a → a < 1 → ∀ z, inside a z →
      ‖value F z‖ * (1-a)^d ≤ D := by
  obtain ⟨L,l,t⟩ := increments h e
  obtain ⟨B,b,w⟩ := h.growth
  have s := series.mul_left L
  refine ⟨B + ∑' n : ℕ, L*ratio^n, add_nonneg b
    (tsum_nonneg fun n => by unfold ratio; positivity),fun a p q z hz => ?_⟩
  have r := sub_pos.mpr q
  have k : 0 < (1-a)^d := by positivity
  have j := fun n => (le_div_iff₀ k).mpr (t a p q n z hz)
  have v := s.div_const ((1-a)^d)
  have u : Summable (fun n => ‖delta F n z‖) :=
    (v.of_norm_bounded j : Summable (fun n => delta F n z)).norm
  have x := (norm_tsum_le_tsum_norm u).trans (u.tsum_le_tsum j v)
  rw [tsum_div_const] at x
  apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) k.le).trans
  rw [add_mul]
  apply add_le_add _ ((le_div_iff₀ k).mp x)
  have y := w 0 z
  rw [height,pow_zero,mul_one] at y
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ r.le (by linarith : 1-a ≤ 1))).trans y

theorem angle {z : ℂ} {R r : ℝ} (p : 0 < r) (b : ‖z‖ ≤ R) (u : z.im < 0)
    (v : r*(4*R) ≤ -z.im) : sector (1-r) z := by
  have x : 0 < (z*Complex.I).re := by simpa using u
  have w := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl x)
  have t := Real.sin_le (sub_nonneg.mpr w.le)
  rw [Real.sin_pi_div_two_sub,Real.cos_abs] at t
  have m := mul_le_mul_of_nonneg_left t (norm_nonneg (z*Complex.I))
  rw [Complex.norm_mul_cos_arg,Complex.norm_mul,Complex.norm_I,mul_one,Complex.mul_I_re] at m
  have n := mul_le_mul_of_nonneg_right b (sub_nonneg.mpr w.le)
  have h : 0 < R := lt_of_lt_of_le (norm_pos_iff.mpr (by intro e; simp [e] at u)) b
  have a := (mul_le_mul_iff_right₀ h).mp
    (show R*(4*r) ≤ R*(Real.pi/2-|(z*Complex.I).arg|) by linarith only [v,m,n])
  exact ⟨u,by linarith only [a,p,mul_lt_mul_of_pos_right Real.pi_lt_four p]⟩

/-- A bound with the same degree in inverse depth and in the norm of the times. -/
def Growth (W : ℂ × ℂ → ℂ) (d : ℕ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ (z : ℂ × ℂ) (y : ℝ), 0 < y → y ≤ 1 →
    y ≤ -z.1.im → y ≤ -z.2.im → ‖W z‖ * y^d ≤ D*(1+‖z‖)^d

theorem polynomial (h : Approx F G) (e : Estimate F G d) : Growth (value F) d := by
  obtain ⟨D,p,b⟩ := angular h e
  refine ⟨D*4^d,by positivity,fun z y hy uy s t => ?_⟩
  let R := 1+‖z‖
  have k : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  let r := y/(4*R)
  have x : 0 < r := by unfold r; positivity
  have v : r*(4*R) = y := div_mul_cancel₀ _ (by positivity)
  have m : r ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 4*R)).mpr (by linarith)
  have f : ‖z‖ ≤ R := le_add_of_nonneg_left zero_le_one
  have u := b (1-r) (by linarith) (by linarith) z
    ⟨angle x ((norm_fst_le z).trans f) (by linarith) (v.le.trans s),
     angle x ((norm_snd_le z).trans f) (by linarith) (v.le.trans t)⟩
  rw [sub_sub_cancel] at u
  rw [← v,mul_pow,← mul_assoc,mul_assoc D,← mul_pow]
  exact mul_le_mul_of_nonneg_right u (by positivity)

end
end FromAxioms.TubeGrowth
