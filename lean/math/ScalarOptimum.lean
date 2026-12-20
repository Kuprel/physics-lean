import math.ScalarSeparation

/-!
# Optimal angular separation for a dimension test

An interior maximum exists by continuity. Two distinct interior global
maxima would give three stationary points. The logarithm of the ratio
of the two speeds has a derivative with affine numerator, ruling this out.
-/
namespace Theory.ScalarSeparation
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ScalarProbe Real Set Filter Topology

def speed (d : ℕ) (u x : ℝ) := (2*(d:ℝ)*u)/(1+u*x)^(2*d+1)

variable {d : ℕ} {u v B x y : ℝ}

theorem speed_pos (hd : 0 < d) (hu : 0 < u) (hx : 0 ≤ x) : 0 < speed d u x := by
  unfold speed
  positivity

theorem rate (hd : 0 < d) (hu : 0 < u) (hx : 0 ≤ x) :
    HasDerivAt (signal d u) (-speed d u x) x := by
  have h : HasDerivAt (fun t : ℝ => 1+u*t) u x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul u).const_add 1
  have p : 0 < 1+u*x := by positivity
  have h₁ := (h.fun_pow (2*d)).inv (pow_ne_zero _ p.ne')
  apply h₁.congr_deriv
  simp only [speed, Nat.cast_mul, Nat.cast_ofNat, pow_succ (1+u*x) (2*d)]
  have j : (1+u*x)^(2*d) = (1+u*x)^(2*d-1)*(1+u*x) :=
    by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [j]
  field_simp

def logRate (d : ℕ) (u x : ℝ) :=
  Real.log (2*(d:ℝ)*u) - (2*(d:ℝ)+1)*Real.log (1+u*x)

def decay (d : ℕ) (u x : ℝ) := (2*(d:ℝ)+1)*u/(1+u*x)

theorem log_speed (hd : 0 < d) (hu : 0 < u) (hx : 0 ≤ x) :
    Real.log (speed d u x) = logRate d u x := by
  rw [speed,Real.log_div (by positivity) (by positivity), Real.log_pow, logRate]
  push_cast
  rfl

theorem log_rate (d : ℕ) (hu : 0 < u) (hx : 0 ≤ x) :
    HasDerivAt (logRate d u) (-decay d u x) x := by
  have h : HasDerivAt (fun t : ℝ => 1+u*t) u x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul u).const_add 1
  apply (((h.log (by positivity)).const_mul (2*(d:ℝ)+1)).const_sub _).congr_deriv
  rw [decay,mul_div_assoc]

theorem single_decay (hu : 0 < u) (hv : 0 < v) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (a : decay d u x = decay (d+1) v x) (b : decay d u y = decay (d+1) v y) :
    x = y := by
  rw [decay,decay,div_eq_div_iff (by positivity) (by positivity)] at a b
  push_cast at a b
  have e : (x-y)*(2*u*v) = 0 := by linear_combination b - a
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (by positivity))

def difference (d : ℕ) (u v t : ℝ) := logRate d u t - logRate (d+1) v t

theorem between (hd : 0 < d) (hu : 0 < u) (hv : 0 < v) (hx : 0 ≤ x) (hxy : x < y)
    (a : speed d u x = speed (d+1) v x) (b : speed d u y = speed (d+1) v y) :
    ∃ t ∈ Ioo x y, decay d u t = decay (d+1) v t := by
  have r (z : ℝ) (hz : 0 ≤ z) : HasDerivAt (difference d u v)
      (-decay d u z - -decay (d+1) v z) z :=
    (log_rate d hu hz).sub (log_rate _ hv hz)
  have e : difference d u v x = difference d u v y := by
    have hy := hx.trans hxy.le
    simp only [difference, ← log_speed hd hu hx, ← log_speed (Nat.succ_pos d) hv hx,
      ← log_speed hd hu hy, ← log_speed (Nat.succ_pos d) hv hy, a,b,sub_self]
  obtain ⟨z,hz,k⟩ := exists_deriv_eq_zero hxy
    (fun t ht => (r t (hx.trans ht.1)).continuousAt.continuousWithinAt) e
  rw [(r z (hx.trans hz.1.le)).deriv] at k
  exact ⟨z,hz,by linarith⟩

theorem gap_derivative (hd : 0 < d) (hB : B ∈ Ioo (0:ℝ) 1) (hx : 0 ≤ x) :
    HasDerivAt (separation d B)
      (-speed (d+1) (fitted (d+1) B) x - -speed d (fitted d B) x) x :=
  (rate (Nat.succ_pos d) (radius_pos (Nat.succ_pos d) hB) hx).sub
    (rate hd (radius_pos hd hB) hx)

theorem no_tie (hd : 0 < d) (hB : B ∈ Ioo (0:ℝ) 1) (hx : 0 ≤ x) (hxy : x < y)
    (a : deriv (separation d B) x = 0) (b : deriv (separation d B) y = 0)
    (e : separation d B x = separation d B y) : False := by
  have q (s : ℝ) (hs : 0 ≤ s) (v : deriv (separation d B) s = 0) :
      speed d (fitted d B) s = speed (d+1) (fitted (d+1) B) s := by
    rw [(gap_derivative hd hB hs).deriv] at v
    linarith
  obtain ⟨z,hz,k⟩ := exists_deriv_eq_zero hxy
    (fun t ht => (gap_derivative hd hB (hx.trans ht.1)).continuousAt.continuousWithinAt) e
  have hu := radius_pos hd hB
  have hv := radius_pos (Nat.succ_pos d) hB
  have hz₀ := hx.trans hz.1.le
  have v := q z hz₀ k
  obtain ⟨s,hs,l⟩ := between hd hu hv hx hz.1 (q x hx a) v
  obtain ⟨t,ht,r⟩ := between hd hu hv hz₀ hz.2 v (q y (hx.trans hxy.le) b)
  exact (hs.2.trans ht.1).ne (single_decay hu hv (hx.trans hs.1.le) (hz₀.trans ht.1.le) l r)

theorem optimum (hd : 2 ≤ d) (hB : B ∈ Ioo (0:ℝ) 1) :
    ∃ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, y ≠ x → separation d B y < separation d B x := by
  have pd : 0 < d := by omega
  have c : ContinuousOn (separation d B) (Icc 0 1) :=
    fun x hx => (gap_derivative pd hB hx.1).continuousAt.continuousWithinAt
  have m : 0 < separation d B (1/2) := (threshold hd hB (by constructor <;> norm_num)).1
  have inner {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (p : 0 < separation d B z) :
      z ∈ Ioo (0:ℝ) 1 := by
    refine ⟨hz.1.lt_of_ne ?_,hz.2.lt_of_ne ?_⟩
    · rintro rfl
      simp [separation,curve,signal] at p
    rintro rfl
    rw [separation,curve,curve,reference (Nat.succ_pos d) hB,reference pd hB,sub_self] at p
    exact (lt_irrefl _) p
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) c
  have a := inner hz (m.trans_le (hmax (by constructor <;> norm_num)))
  have v := (hmax.isLocalMax (Icc_mem_nhds a.1 a.2)).deriv_eq_zero
  refine ⟨z,a, fun t ht ne => (hmax ht).lt_of_ne ?_⟩
  intro e
  have b := inner ht (by rw [e]; exact m.trans_le (hmax (by constructor <;> norm_num)))
  have mt : IsMaxOn (separation d B) (Icc 0 1) t := fun i hi => (hmax hi).trans_eq e.symm
  have w := (mt.isLocalMax (Icc_mem_nhds b.1 b.2)).deriv_eq_zero
  rcases ne.lt_or_gt with h|h
  · exact no_tie pd hB ht.1 h w v e
  exact no_tie pd hB hz.1 h v w e.symm

theorem solution : UnsolvedTargets.scalarResolution :=
  fun _ hd _ hB => ⟨fun _ hx => threshold hd hB hx,optimum hd hB⟩

end
end Theory.ScalarSeparation
