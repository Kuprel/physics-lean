import math.HolographyBenchmarks

/-!
# One exact reference and one noisy return

The fitted radius varies with the trial dimension. Strict convexity
orders the fitted curves at every interior separation. One threshold
then handles infinitely many dimensions. Closed error intervals meeting
at even a single reading prevent a uniform decision.
-/
namespace Theory.ScalarSeparation
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ScalarProbe Real Set

variable {d e : ℕ} {B u v x ε : ℝ}

theorem radius_pos (hd : 0 < d) (hB : B ∈ Ioo (0:ℝ) 1) : 0 < fitted d B := by
  rw [fitted, sub_pos]
  exact Real.one_lt_rpow (one_lt_inv₀ hB.1 |>.mpr hB.2) (by positivity)

theorem reference (hd : 0 < d) (hB : B ∈ Ioo (0:ℝ) 1) :
    signal d (fitted d B) 1 = B := by
  rw [signal, fitted, mul_one, add_sub_cancel, ← Real.rpow_mul_natCast (inv_nonneg.mpr hB.1.le)]
  push_cast
  rw [one_div_mul_cancel (by positivity), Real.rpow_one, inv_inv]

theorem radius_unique (hd : 0 < d) (hu : 0 < u) (h : signal d u 1 = B) :
    fitted d B = u := by
  rw [← h,signal,mul_one,fitted,inv_inv,← Real.rpow_natCast_mul (by positivity)]
  push_cast
  rw [mul_one_div_cancel (by positivity),Real.rpow_one,add_sub_cancel_left]

theorem power_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (h : (a^(2*d))⁻¹ = (b^(2*e))⁻¹) :
    b ^ ((e:ℝ)/d) = a := by
  apply (pow_left_inj₀ (Real.rpow_nonneg hb.le _) ha.le (show 2*d ≠ 0 by positivity)).mp
  rw [← Real.rpow_mul_natCast hb.le, inv_inj.mp h, ← Real.rpow_natCast b (2*e)]
  congr 1
  push_cast
  field_simp

theorem chord {q : ℝ} (hq : 1 < q) (hv : 0 < v) (hx : x ∈ Ioo (0:ℝ) 1) :
    (1+v*x)^q < 1 + ((1+v)^q - 1)*x := by
  have h := (strictConvexOn_rpow hq).2
    (mem_Ici.mpr (zero_le_one' ℝ))
    (mem_Ici.mpr (show 0 ≤ 1+v by positivity))
    (by linarith : (1:ℝ) ≠ 1+v) (sub_pos.mpr hx.2) hx.1 (sub_add_cancel 1 x)
  simp only [smul_eq_mul,Real.one_rpow] at h
  rw [show (1-x)*1+x*(1+v) = 1+v*x by ring] at h
  linarith only [h]

theorem compare (hd : 0 < d) (he : d < e) (hu : 0 < u) (hv : 0 < v)
    (hx : x ∈ Ioo (0:ℝ) 1) (h : signal d u 1 = signal e v 1) :
    signal d u x < signal e v x := by
  rw [signal,signal,mul_one,mul_one] at h
  have a := power_ratio (by positivity) (by positivity) hd h
  have q : 1 < (e:ℝ)/d := (one_lt_div (by positivity)).mpr (by exact_mod_cast he)
  have b := chord q hv hx
  rw [a,add_sub_cancel_left] at b
  have : 0 < x := hx.1
  have c := pow_lt_pow_left₀ b (by positivity) (show 2*d ≠ 0 by positivity)
  rw [← Real.rpow_mul_natCast (by positivity),
    show (e:ℝ)/d*((2*d:ℕ):ℝ) = ((2*e:ℕ):ℝ) by push_cast; field_simp,
    Real.rpow_natCast] at c
  exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr c

theorem ordered (hd : 0 < d) (he : d < e) (hB : B ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    curve d B x < curve e B x :=
  compare hd he (radius_pos hd hB) (radius_pos (hd.trans he) hB) hx
    ((reference hd hB).trans (reference (hd.trans he) hB).symm)

theorem ordered_le (hd : 0 < d) (he : d ≤ e) (hB : B ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Ioo (0:ℝ) 1) : curve d B x ≤ curve e B x := by
  rcases he.eq_or_lt with rfl | he
  · exact le_rfl
  exact (ordered hd he hB hx).le

theorem possible (hB : B ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1)
    (he : 2*ε < separation d B x) : decodes d B x ε := by
  refine ⟨Iic (curve d B x + ε), fun j hj u hu ref y hy => ?_⟩
  rw [← radius_unique (by omega : 0 < j) hu ref, ← curve, abs_le] at hy
  rw [mem_Iic]
  constructor
  · intro b
    by_contra! hj'
    have z := ordered_le (Nat.succ_pos d) hj' hB hx
    unfold separation at he
    linarith
  intro b
  have z := ordered_le (show 0 < j by omega) b hB hx
  linarith

theorem necessary (hd : 2 ≤ d) (hB : B ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1)
    (h : decodes d B x ε) : 2*ε < separation d B x := by
  obtain ⟨S,H⟩ := h
  have p : 0 < d := by omega
  have hlt := ordered p (Nat.lt_succ_self d) hB hx
  let y := (curve d B x + curve (d+1) B x)/2
  by_contra! he
  unfold separation at he
  have step (j : ℕ) (hj : 2 ≤ j) (w : |y-curve j B x| ≤ ε) : y ∈ S ↔ j ≤ d :=
    H j hj _ (radius_pos (by omega) hB) (reference (by omega) hB) _ w
  have a := (step d hd (by rw [abs_le]; dsimp [y]; constructor <;> linarith)).mpr le_rfl
  have b := (step (d+1) (by omega) (by rw [abs_le]; dsimp [y]; constructor <;> linarith)).mp a
  omega

theorem threshold (hd : 2 ≤ d) (hB : B ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < separation d B x ∧ ∀ ε : ℝ, 0 ≤ ε → (decodes d B x ε ↔ 2*ε < separation d B x) :=
  ⟨sub_pos.mpr (ordered (by omega) (Nat.lt_succ_self d) hB hx),
    fun _ _ => ⟨necessary hd hB hx,possible hB hx⟩⟩

end
end Theory.ScalarSeparation

