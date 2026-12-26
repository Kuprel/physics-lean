import math.BMNBESMoments

/-!
# A sign criterion for the lowest nonvanishing mixed Fourier coefficient
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Set

def pivot := √3/2

theorem pivot_pos : 0 < pivot := by unfold pivot; positivity
theorem pivot_sq : pivot^2 = 3/4 := by rw [pivot,div_pow,sq_sqrt (by norm_num)]; norm_num
theorem pivot_lt : pivot < 1 := by nlinarith [pivot_sq]

variable {f : ℝ → ℝ} {a x : ℝ}

def centered (f : ℝ → ℝ) (a x : ℝ) :=
  harmonicS 1 x * (f (a*sin x) - f (a*pivot)/pivot*sin x)

theorem third_angle (x : ℝ) :
    harmonicS 1 x = 4*sin x*(pivot^2-sin x^2) := by rw [odd_next,pivot_sq]; ring

theorem centered_nonneg (hf : StrictAntiOn (fun z => f z / z) (Ioi 0))
    (ha : 0 < a) (hx : x ∈ Icc 0 π) : 0 ≤ centered f a x := by
  have p := pivot_pos
  have u := sin_nonneg_of_mem_Icc hx
  rw [centered,third_angle]
  rcases u.eq_or_lt with z|q
  · simp [← z]
  rcases le_total (sin x) pivot with c|c
  · have b := hf.antitoneOn (show a*sin x ∈ Ioi 0 from mul_pos ha q)
      (show a*pivot ∈ Ioi 0 from mul_pos ha p) (mul_le_mul_of_nonneg_left c ha.le)
    apply mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (by gcongr)))
    apply sub_nonneg.mpr
    field_simp at b ⊢
    exact b
  have b := hf.antitoneOn (show a*pivot ∈ Ioi 0 from mul_pos ha p)
    (show a*sin x ∈ Ioi 0 from mul_pos ha q) (mul_le_mul_of_nonneg_left c ha.le)
  apply mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (by gcongr)))
  apply sub_nonpos.mpr
  field_simp at b ⊢
  exact b

theorem centered_pos (hf : StrictAntiOn (fun z => f z / z) (Ioi 0))
    (ha : 0 < a) : 0 < centered f a (π/2) := by
  have p := pivot_pos
  have b := hf (show a*pivot ∈ Ioi 0 from mul_pos ha p) (show a ∈ Ioi 0 from ha)
    (mul_lt_of_lt_one_right ha pivot_lt)
  rw [centered,odd_next,sin_pi_div_two,mul_one,mul_one]
  apply mul_pos_of_neg_of_neg (by norm_num)
  apply sub_neg.mpr
  dsimp only at b
  field_simp at b ⊢
  exact b

theorem positive_slice (hc : Continuous f) (hf : StrictAntiOn (fun z => f z / z) (Ioi 0))
    (ha : 0 < a) : 0 < mean π (fun x => harmonicS 1 x * f (a*sin x)) := by
  have c : Continuous (centered f a) := by unfold centered harmonicS; fun_prop
  have b : 0 < mean π (centered f a) := div_pos (intervalIntegral.integral_pos pi_pos
    c.continuousOn (fun _ h => centered_nonneg hf ha (Ioc_subset_Icc_self h))
    ⟨π/2,⟨by positivity,by linarith [pi_pos]⟩,centered_pos hf ha⟩) pi_pos
  have e (x : ℝ) : centered f a x =
      harmonicS 1 x*f (a*sin x) - (f (a*pivot)/pivot)*sinPair 1 x := by
    rw [centered,sinPair]
    ring
  have r : Continuous (fun x => harmonicS 1 x * f (a*sin x)) := by unfold harmonicS; fun_prop
  rw [funext e,mean_sub π r (g := fun x => f (a*pivot)/pivot*sinPair 1 x)
    (continuous_const.mul (sinPair_cont 1)),mean_mul,sinPair_mean,
    ite_eq_right (one_ne_zero : (1:ℕ) ≠ 0),mul_zero,sub_zero] at b
  exact b

end
end Theory.PlaneWave.BES
