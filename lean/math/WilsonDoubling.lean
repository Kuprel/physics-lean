import math.WilsonRatios

/-!
# Quadratic estimates across scales for reflected increments

Convexity of the second differences gains two powers of distance.
A quadratic upper bound at double distance can therefore absorb a
growing prefactor. It suffices to iterate along a single dyadic sequence.
-/

set_option autoImplicit false

namespace Theory.WilsonHankel
noncomputable section
open Real Filter Topology Set

variable {s f : ℕ → ℝ}

/-- Two powers gained for the reflected increment. -/
theorem HankelSteps.even_bound (h : HankelSteps (secondDiff s))
    (l : Tendsto s atTop (𝓝 0)) (n : ℕ) :
    ((n:ℝ)+1)^2 * secondDiff s (2*n) ≤ s n := by
  let q (i : ℕ) := s (n+i)
  have e (i : ℕ) : secondDiff q i = secondDiff s (n+i) := by
    simp only [q, secondDiff, add_assoc]
  have c : DiscreteConvex (secondDiff q) (2*n) := by
    intro i _
    unfold secondDiff
    change 0 ≤ secondDiff q i - 2 * secondDiff q (i + 1) + secondDiff q (i + 2)
    rw [e,e,e,← add_assoc,← add_assoc]
    linarith only [h (n+i) 1]
  have u := central_second c
  rw [e,two_mul] at u
  rw [two_mul]
  apply u.trans
  have a := antitone_of_convex_limit ((h.anti (second_limit l)).le_of_tendsto
    (second_limit l)) l
  simp only [q, add_zero]
  linarith only [a (show n+(n+1) ≤ n+(n+n+2) by omega),a.le_of_tendsto l (n+(n+1))]

/-- Starting below one at just one scale suffices. -/
theorem geometric_of_square {N : ℕ} (p : 0 < N) (a : f N < 1)
    (b : ∀ i, N ≤ i → f (2*i) ≤ (f i)^2) (c : ∀ i, N ≤ i → 0 ≤ f i) :
    ∃ α : ℝ, 0 < α ∧ ∃ᶠ i in atTop, f i ≤ (exp (-α)^2)^i := by
  let u := (1 + f N)/2
  have e := c N le_rfl
  have v : 0 < u := by unfold u; linarith
  have t : u < 1 := by unfold u; linarith
  let α := -log u / (2*N)
  have d : 0 < α := div_pos (neg_pos.mpr (log_neg v t)) (by positivity)
  have z : f N ≤ (exp (-α)^2)^N := by
    rw [← pow_mul,← exp_natCast_mul,Nat.cast_mul,Nat.cast_ofNat]
    rw [show (2:ℝ)*N * -α = log u by unfold α; field_simp,exp_log v]
    unfold u
    linarith
  refine ⟨α,d,frequently_atTop.mpr (fun k => ?_)⟩
  suffices ∃ i, k ≤ i ∧ N ≤ i ∧ f i ≤ (exp (-α)^2)^i by
    obtain ⟨i,j,_,l⟩ := this
    exact ⟨i,j,l⟩
  induction k with
  | zero => exact ⟨N,Nat.zero_le _,le_rfl,z⟩
  | succ k ih =>
    obtain ⟨i,j,r,w⟩ := ih
    refine ⟨2*i,by omega,by omega,(b i r).trans ?_⟩
    rw [mul_comm 2 i,pow_mul]
    exact pow_le_pow_left₀ (c i r) w _

/-- The prefactor may grow, provided it has bounded doubling and
its product with the signal still tends to zero. -/
theorem weighted_square {w : ℕ → ℝ} {D : ℝ} (p : 1 ≤ D)
    (a : ∀ᶠ n in atTop, 1 ≤ w n) (b : ∀ᶠ n in atTop, w (2*n) ≤ D*w n)
    (c : ∀ᶠ n in atTop, 0 ≤ f n) (l : Tendsto (fun n => w n*f n) atTop (𝓝 0))
    (e : ∀ᶠ n in atTop, f (2*n) ≤ w n * (f n)^2) :
    ∃ α : ℝ, 0 < α ∧ ∃ᶠ i in atTop, f i ≤ (exp (-α)^2)^i := by
  let g n := D * (w n * f n)
  have t : Tendsto g atTop (𝓝 0) := by simpa only [mul_zero] using l.const_mul D
  have u : ∀ᶠ n in atTop, f n ≤ g n ∧ g (2*n) ≤ (g n)^2 ∧ 0 ≤ g n := by
    have h := (show Tendsto (fun n : ℕ => 2*n) atTop atTop from
      tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id).eventually a
    filter_upwards [a,b,c,e,h] with n v r j z q
    have lD := zero_le_one.trans p
    have s := zero_le_one.trans v
    have o := zero_le_one.trans q
    refine ⟨(le_mul_of_one_le_left j v).trans (le_mul_of_one_le_left
      (mul_nonneg s j) p),?_,mul_nonneg lD (mul_nonneg s j)⟩
    calc
      g (2*n) ≤ D * ((D*w n) * (w n*(f n)^2)) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left z o).trans (mul_le_mul_of_nonneg_right r (by positivity))) lD
      _ = (g n)^2 := by unfold g; ring
  obtain ⟨N,h⟩ := eventually_atTop.mp
    ((u.and (t.eventually (gt_mem_nhds zero_lt_one))).and (eventually_gt_atTop 0))
  obtain ⟨α,d,y⟩ := geometric_of_square (h N le_rfl).2 (h N le_rfl).1.2
    (fun n j => (h n j).1.1.2.1) (fun n j => (h n j).1.1.2.2)
  exact ⟨α,d,(y.and_eventually u).mono fun _ q => q.2.1.trans q.1⟩


/-- If the initial upper bound has exponent k+1 after taking two
differences, any loss up to the kth power still permits iteration. -/
theorem HankelSteps.square_rate (h : HankelSteps (secondDiff s))
    (l : Tendsto s atTop (𝓝 0)) {k : ℕ} {A C : ℝ} (p : 1 ≤ C)
    (q : ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)^k * s n ≤ A*((n:ℝ)+1))
    (b : ∀ᶠ n : ℕ in atTop, secondDiff s (2*(2*n)) ≤
      C*((n:ℝ)+1)^k * (secondDiff s (2*n))^2) :
    ∃ α : ℝ, 0 < α ∧ ∀ i, s (i+1) ≤ exp (-α)*s i := by
  let w (n : ℕ) := C * ((n:ℝ)+1)^k
  have e := zero_le_one.trans p
  have a (n : ℕ) : 1 ≤ w n :=
    one_le_mul_of_one_le_of_one_le p (one_le_pow₀ (by simp))
  have d (n : ℕ) : w (2*n) ≤ (2:ℝ)^k * w n := by
    unfold w
    rw [mul_left_comm,← mul_pow]
    apply mul_le_mul_of_nonneg_left _ e
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
  have r (n : ℕ) : 0 ≤ secondDiff s (2*n) :=
    (h.anti (second_limit l)).le_of_tendsto (second_limit l) _
  have u : Tendsto (fun n : ℕ => w n * secondDiff s (2*n)) atTop (𝓝 0) := by
    have z : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds ((tendsto_const_nhds (x := C*A)).div_atTop z)
      (Eventually.of_forall fun n => mul_nonneg (zero_le_one.trans (a n)) (r n)) ?_
    filter_upwards [q] with n t
    have v : 0 < (n:ℝ)+1 := by positivity
    rw [le_div_iff₀ v]
    apply le_of_mul_le_mul_right _ v
    calc
      _ = C * (((n:ℝ)+1)^k * (((n:ℝ)+1)^2 * secondDiff s (2*n))) := by
        unfold w
        ring
      _ ≤ C * (A*((n:ℝ)+1)) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (h.even_bound l n) (by positivity)).trans t) e
      _ = _ := (mul_assoc _ _ _).symm
  obtain ⟨α,i,j⟩ := weighted_square (f := fun n => secondDiff s (2*n))
    (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := k))
    (Eventually.of_forall a) (Eventually.of_forall d) (Eventually.of_forall r) u b
  refine ⟨α,i,recover_ratio l ((h.ratio_iff (exp_pos _)).mpr ⟨1,?_⟩)⟩
  simpa only [one_mul] using j


end
end Theory.WilsonHankel
