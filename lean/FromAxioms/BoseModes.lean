import FromAxioms.PhotonModes

/-!
# Spinless Bose modes in the periodic box

Use x = p/√(2m), so that E = ‖x‖² and the mode spacing is
a = 2πℏ/(L√(2m)). Here b = -μ/T, with T in energy units. The zero
mode is removed even at strictly positive b. Its density will be
added back when imposing number conservation.
-/
namespace FromAxioms.ModeLattice.Bose
open MeasureTheory Real Filter Topology Set
noncomputable section
variable {d : ℕ} {T m h b : ℝ} {a u : ℕ → ℝ}
def occ (T b r : ℝ) := 1 / (exp (1/T*r^2 + b) - 1)
def excited (T b : ℝ) (x : Space d) := if x = 0 then 0 else occ T b ‖x‖
def gas (d : ℕ) (T a b : ℝ) := density a (excited (d:=d) T b)
def scale (m h : ℝ) (d : ℕ) := (√(2*m)/(2*π*h))^d
def cap (m h T : ℝ) := BoseIntegral.zeta (3/2) * (m*T/(2*π*h^2)) ^ (3/2:ℝ)

theorem denom (ht : 0 < T) (hb : 0 ≤ b) {r : ℝ} (hr : 0 < r) :
    0 < exp (1/T*r^2 + b) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))

theorem positive (ht : 0 < T) (hb : 0 ≤ b) {r : ℝ} (hr : 0 < r) :
    0 ≤ occ T b r := (one_div_pos.mpr (denom ht hb hr)).le

theorem upper (ht : 0 < T) (hb : 0 ≤ b) {r : ℝ} (hr : 0 < r) :
    occ T b r ≤ occ T 0 r := by
  apply one_div_le_one_div_of_le (denom ht le_rfl hr)
  exact sub_le_sub (exp_monotone (add_le_add le_rfl hb)) le_rfl

theorem antitone (ht : 0 < T) : AntitoneOn (occ T 0) (Ioi 0) := by
  intro r hr s _ hrs
  apply one_div_le_one_div_of_le (denom ht le_rfl hr)
  exact sub_le_sub (exp_monotone (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hr) hrs 2) (by positivity)) le_rfl)) le_rfl

theorem approach (ht : 0 < T) (hu : Tendsto u atTop (𝓝 0))
    (x : Space d) (hx : x ≠ 0) (y : ℕ → Space d) (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => excited T (u n) (y n)) atTop (𝓝 (occ T 0 ‖x‖)) := by
  have e := (Real.continuous_exp.continuousAt.tendsto.comp
    (((hy.norm.pow 2).const_mul (1/T)).add hu)).sub_const 1
  refine (tendsto_const_nhds.div e (denom ht le_rfl (norm_pos_iff.mpr hx)).ne').congr' ?_
  filter_upwards [hy.eventually_ne hx] with n hn
  simp [excited, hn,occ]

theorem substitute (hd : 0 < d) (T : ℝ) (r : ℝ) (hr : 0 < r) :
    r^((2:ℝ)-1) • BoseIntegral.weight (d/2) (1/T) (r^(2:ℝ)) =
      r^(d-1) * occ T 0 r := by
  have he : (1:ℝ) + 2*((d:ℝ)/2-1) = ↑(d-1) := by
    rw [Nat.cast_sub hd,Nat.cast_one]
    ring
  rw [BoseIntegral.weight,occ,smul_eq_mul,← mul_div_assoc,
    ← Real.rpow_mul hr.le,← Real.rpow_add hr,show (2:ℝ)-1=1 by norm_num,he,Real.rpow_natCast,
    Real.rpow_two,add_zero]
  ring

theorem dimension [NeZero d] (ht : 0 < T) :
    Integrable (fun x : Space d => occ T 0 ‖x‖) ↔ 2 < d := by
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  rw [integrable_fun_norm_addHaar,← ContinuumGas.dimension d hd ht,
    ← integrableOn_Ioi_comp_rpow_iff' (BoseIntegral.weight (d/2) (1/T)) (show (2:ℝ) ≠ 0 by norm_num)]
  simp only [Space,finrank_euclideanSpace_fin,smul_eq_mul]
  exact integrableOn_congr_fun (fun r hr => (substitute hd T r hr).symm) measurableSet_Ioi

theorem capacity (hm : 0 < m) (hh : 0 < h) (ht : 0 < T) :
    scale m h 3 * (∫ x : Space 3, occ T 0 ‖x‖) = cap m h T := by
  rw [cap,← ContinuumGas.critical hm hh ht,radial,
    ← integral_comp_rpow_Ioi_of_pos (g:=ContinuumGas.excited m h T) (by norm_num : (0:ℝ)<2),
    ← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr' := mem_Ioi.mp hr
  dsimp only
  rw [scale,occ,ContinuumGas.excited,show (2:ℝ)-1=1 by norm_num, Real.rpow_one,
    Real.rpow_two,Real.sqrt_mul (show 0 ≤ 2*m by positivity),Real.sqrt_sq hr'.le,smul_eq_mul,add_zero,
    div_mul_eq_mul_div 1 T (r^2),one_mul,div_pow,show (√(2*m))^3=2*m*√(2*m) by
      rw [pow_succ,Real.sq_sqrt (by positivity)]]
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  have hp := pi_pos
  field_simp

theorem saturation (ha : ∀ n, 0 < a n) (hl : Tendsto a atTop (𝓝 0))
    (ht : 0 < T) (hm : 0 < m) (hh : 0 < h)
    (hb : ∀ n, 0 ≤ u n) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => scale m h 3 * gas 3 T (a n) (u n)) atTop (𝓝 (cap m h T)) := by
  rw [← capacity hm hh ht]
  apply Tendsto.const_mul
  apply limit ha hl _ ((dimension (d:=3) ht).mpr (by decide)) (antitone ht)
    (fun _ hr => positive ht le_rfl hr)
  · simp [excited]
  · intro n y hy
    have h := norm_pos_iff.mpr hy
    rw [excited,if_neg hy,Real.norm_of_nonneg (positive ht (hb n) h)]
    exact upper ht (hb n) h
  exact approach ht hu
end
end FromAxioms.ModeLattice.Bose
