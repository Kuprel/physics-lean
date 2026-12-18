import math.Scales

/-!
# Energy conservation for two-level radiation packets

In units c = kB = 1 use x = √(4πG/ℏ) M and the same units for packet
energies. Each level has four internal states. The current block has
target frequency f, v remaining positions and r remaining upper levels.
The mass is an observable, with one value for each allowed suffix.

-/

namespace Theory.PolarizedShell
noncomputable section
open Real Filter Topology

def scale (G ℏ : ℝ) := √(4 * π * G / ℏ)

theorem area_identity {G ℏ : ℝ} (hG : 0 < G) (hh : 0 < ℏ) (M : ℝ) :
    Scales.area G 1 M / (4 * G * ℏ) = (scale G ℏ * M)^2 := by
  unfold scale Scales.area
  rw [mul_pow, sq_sqrt (by positivity)]
  field_simp
  ring

theorem temperature_identity {G ℏ : ℝ} (hG : 0 < G) (hh : 0 < ℏ) (M E : ℝ) :
    E / Scales.temperature G ℏ 1 1 M = 2 * (scale G ℏ * M) * (scale G ℏ * E) := by
  have h : scale G ℏ ^ 2 = 4 * π * G / ℏ := sq_sqrt (by positivity)
  unfold Scales.temperature
  rw [div_div_eq_mul_div]
  calc
    _ = 2 * (4 * π * G / ℏ) * M * E := by ring
    _ = _ := by rw [← h]; ring

def mass (s v r f δ : ℝ) := 2 * √s + (r - f * v) * δ

def energy (s y f δ : ℝ) := 2 * (√s - √(s - 1)) + (y - f) * δ

/-- The energy identity holds separately for every surviving amplitude. -/
theorem step (s v r f δ y : ℝ) :
    mass s v r f δ = energy s y f δ + mass (s - 1) (v - 1) (r - y) f δ := by
  unfold mass energy
  ring

theorem boundary (s v f δ : ℝ) : mass s v (f * v) f δ = 2 * √s := by simp [mass]

theorem empty (f δ : ℝ) : mass 0 0 0 f δ = 0 := by simp [mass]

theorem level_gap (s f δ : ℝ) : energy s 1 f δ - energy s 0 f δ = δ := by
  unfold energy
  ring

variable {s v r f δ y S b : ℝ}

/-- Control of charge fluctuations on the entire allowed suffix space. -/
theorem fluctuation (hr : 0 ≤ r) (hrv : r ≤ v) (hf : 0 ≤ f) (hf' : f ≤ 1) :
    |r - f * v| ≤ v := by
  have hv := hr.trans hrv
  have hfv := mul_le_mul_of_nonneg_right hf' hv
  have h0 := mul_nonneg hf hv
  rw [abs_le]
  constructor <;> linarith

theorem scale_bound (hsS : s ≤ S) (hδ : 0 ≤ δ)
    (hd : 4 * √S * δ ≤ 1) : 4 * √s * δ ≤ 1 := by
  refine le_trans ?_ hd
  gcongr

theorem positive_emission (hs : 1 ≤ s) (hy : 0 ≤ y) (hf : f ≤ 1)
    (hδ : 0 ≤ δ) (hd : 4 * √s * δ ≤ 1) : 0 < energy s y f δ := by
  have hs' : 0 < s := by linarith
  have h₁ := Real.sq_sqrt hs'.le
  have h₂ := Real.sq_sqrt (sub_nonneg.mpr hs)
  have h₃ := sq_nonneg (√s - √(s - 1))
  have h₄ := mul_nonneg (show 0 ≤ y - f + 1 by linarith) (mul_nonneg hδ (sqrt_nonneg s))
  refine pos_of_mul_pos_left ?_ (sqrt_nonneg s)
  unfold energy
  nlinarith

theorem mass_bounds (hs : 0 ≤ s) (hv : v ≤ s) (hc : |r - f*v| ≤ v)
    (hδ : 0 ≤ δ) (hd : 4 * √s * δ ≤ 1) :
    7/4 * √s ≤ mass s v r f δ ∧ mass s v r f δ ≤ 9/4 * √s := by
  have h := mul_le_mul_of_nonneg_right hd (sqrt_nonneg s)
  have e : 4 * √s * δ * √s = 4 * s * δ := by
    calc
      _ = 4 * (√s)^2 * δ := by ring
      _ = _ := by rw [sq_sqrt hs]
  rw [e] at h
  have hm : |(r - f*v)*δ| ≤ s*δ := by
    rw [abs_mul, abs_of_nonneg hδ]
    exact mul_le_mul_of_nonneg_right (hc.trans hv) hδ
  rw [abs_le] at hm
  unfold mass
  constructor <;> linarith

/-- The whole suffix space fits even at the lowest allowed mass. -/
theorem capacity (n : ℕ) (hx : 7/4 * √(n : ℝ) ≤ s) :
    (8 : ℝ) ^ n ≤ exp (s ^ 2) := by
  have h8 : log 8 ≤ 3 := by
    rw [show (8 : ℝ) = 2^3 by norm_num, log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  have hs := pow_le_pow_left₀ (by positivity) hx 2
  rw [mul_pow, sq_sqrt (by positivity)] at hs
  linarith [mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg (α := ℝ) n),
    Nat.cast_nonneg (α := ℝ) n]

def bulkGap (S : ℝ) := log 2 / (4 * √S)
def tailGap (S : ℝ) := 1 / (4 * S)

theorem bulk_scale (hS : 0 < S) : 0 < bulkGap S ∧ 4 * √S * bulkGap S ≤ 1 := by
  have hl := log_pos (show (1:ℝ) < 2 by norm_num)
  unfold bulkGap
  refine ⟨by positivity, ?_⟩
  rw [mul_div_cancel₀ _ (by positivity)]
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem tail_scale (hS : 1 ≤ S) : 0 < tailGap S ∧ 4 * √S * tailGap S ≤ 1 := by
  have hp : 0 < S := by linarith
  have hu : √S ≤ S := by nlinarith [sq_sqrt hp.le, sqrt_nonneg S]
  unfold tailGap
  refine ⟨by positivity, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

/-- Gibbs probability of the upper energy for equal level multiplicities. -/
def upper (z : ℝ) := 1 / (1 + exp z)

theorem boltzmann (x e Δ : ℝ) :
    exp (-2*x*(e+Δ)) / (exp (-2*x*e) + exp (-2*x*(e+Δ))) = upper (2*x*Δ) := by
  unfold upper
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [mul_add, mul_one, one_mul, ← exp_add, show -2*x*(e+Δ) + 2*x*Δ = -2*x*e by ring]
  ring

private theorem upper_diff {a c : ℝ} (h : a ≤ c) : upper a - upper c ≤ c - a := by
  have he : exp (a - c) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hprod : exp (a - c) * upper a ≤ upper c := by
    unfold upper
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity),
      mul_add, mul_one, one_mul, ← exp_add, sub_add_cancel]
    linarith
  have h1 : upper a ≤ 1 := by
    unfold upper
    rw [div_le_iff₀ (by positivity)]
    linarith [exp_pos a]
  calc
    _ ≤ upper a - exp (a - c) * upper a := by linarith
    _ = (1 - exp (a - c)) * upper a := by ring
    _ ≤ 1 - exp (a - c) := mul_le_of_le_one_right (by linarith) h1
    _ ≤ c - a := by linarith [add_one_le_exp (a - c)]

theorem upper_lipschitz (a c : ℝ) : |upper a - upper c| ≤ |a - c| := by
  have aux (x y : ℝ) (h : x ≤ y) : |upper x - upper y| ≤ |x - y| := by
    have hmono : upper y ≤ upper x := by
      unfold upper
      exact one_div_le_one_div_of_le (by positivity) (by linarith [exp_le_exp.mpr h])
    rw [abs_of_nonneg (by linarith : 0 ≤ upper x - upper y),
      abs_of_nonpos (by linarith : x - y ≤ 0)]
    linarith [upper_diff h]
  rcases le_total a c with h|h
  · exact aux a c h
  · rw [abs_sub_comm, abs_sub_comm a]
    exact aux c a h

/-- A uniform pre-emission exponent estimate in any ordinary block. -/
theorem bulk_exponent (hb : 0 < b) (hS : b^2 ≤ S) (hs : 0 ≤ s) (hle : s ≤ S)
    (ht : S - s ≤ b) (hc : |r - f*v| ≤ b) :
    |2 * mass s v r f (bulkGap S) * bulkGap S - log 2| ≤ 2 / b := by
  have hp : 0 < S := lt_of_lt_of_le (by positivity) hS
  obtain ⟨hd, hscale⟩ := bulk_scale hp
  have hgap : 4 * √S * bulkGap S = log 2 := by
    unfold bulkGap
    rw [mul_div_cancel₀ _ (by positivity)]
  have hdS : √s ≤ √S := sqrt_le_sqrt hle
  have hroot : (√S - √s) * √S ≤ b := by
    nlinarith [sq_sqrt hp.le, sq_sqrt hs, mul_nonneg (sub_nonneg.mpr hdS) (sqrt_nonneg s)]
  have hcharge := mul_le_mul hc (show bulkGap S * √S ≤ 1/4 by linarith)
    (by positivity) hb.le
  have hm : |mass s v r f (bulkGap S) - 2 * √S| * √S ≤ 9 / 4 * b := by
    have ha : |(mass s v r f (bulkGap S) - 2 * √S) * √S| ≤ 9 / 4 * b := by
      rw [abs_le]
      unfold mass
      have hq := mul_nonneg (sub_nonneg.mpr hdS) (sqrt_nonneg S)
      have hi := mul_le_mul_of_nonneg_right (le_abs_self (r - f*v))
        (show 0 ≤ bulkGap S * √S by positivity)
      have hj := mul_le_mul_of_nonneg_right (neg_le_abs (r - f*v))
        (show 0 ≤ bulkGap S * √S by positivity)
      constructor <;> linarith
    rwa [abs_mul, abs_of_nonneg (sqrt_nonneg S)] at ha
  have hbound := mul_le_mul hm (show 2 * bulkGap S * √S ≤ 1/2 by linarith)
    (by positivity) (by positivity)
  have heq : |2 * mass s v r f (bulkGap S) * bulkGap S - log 2| * S =
      |mass s v r f (bulkGap S) - 2 * √S| * √S * (2 * bulkGap S * √S) := by
    rw [show 2 * mass s v r f (bulkGap S) * bulkGap S - log 2 =
       (mass s v r f (bulkGap S) - 2 * √S) * (2 * bulkGap S) by linarith,
       abs_mul, abs_of_pos (show 0 < 2 * bulkGap S by positivity)]
    linear_combination - |mass s v r f (bulkGap S) - 2 * √S| * (2 * bulkGap S) *
      (sq_sqrt hp.le)
  rw [← heq] at hbound
  apply (le_div_iff₀ hb).mpr
  apply le_of_mul_le_mul_right _ hb
  have h := mul_le_mul_of_nonneg_left hS
    (abs_nonneg (2 * mass s v r f (bulkGap S) * bulkGap S - log 2))
  linarith

/-- The final block also controls the very last step. -/
theorem tail_exponent {x : ℝ} (hb : 0 < b) (hS : b^2 ≤ S)
    (hx : 0 ≤ x) (hi : x ≤ 9/4 * √S) : |2*x*tailGap S - 0| ≤ 2 / b := by
  have hp : 0 < S := lt_of_lt_of_le (by positivity) hS
  have hb' : b ≤ √S := by nlinarith [sq_sqrt hp.le, sqrt_nonneg S]
  have hm := mul_le_mul hi hb' hb.le (by positivity)
  unfold tailGap
  rw [sub_zero, abs_of_nonneg (by positivity), ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) hb]
  nlinarith [sq_sqrt hp.le]

theorem upper_bulk {z : ℝ} (h : |z - log 2| ≤ 2 / b) :
    |upper z - 1/3| ≤ 2 / b := by
  have h₀ : upper (log 2) = 1/3 := by rw [upper, exp_log (by norm_num)]; norm_num
  rw [← h₀]
  exact (upper_lipschitz _ _).trans h

theorem upper_tail {z : ℝ} (h : |z - 0| ≤ 2 / b) :
    |upper z - 1/2| ≤ 2 / b := by
  have h₀ : upper 0 = 1/2 := by norm_num [upper]
  rw [← h₀]
  exact (upper_lipschitz _ _).trans h

def blockSize (n : ℕ) := Nat.findGreatest (fun j => j^3 ≤ n) n

theorem blockSize_grows : Tendsto blockSize atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop (m^3)] with n hn hn'
  exact Nat.le_findGreatest (P := fun j => j^3 ≤ n) hn hn'

def errorBound (n k : ℕ) : ℝ :=
  ((k:ℝ) * (k + 1) + 4 * k) / (2 * (blockSize n : ℝ))

theorem error_limit (k : ℕ) : Tendsto (fun n => errorBound n k) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (blockSize n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp blockSize_grows
  have h2 := ht.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  exact tendsto_const_nhds.div_atTop h2

/-- All energy branches have positive emission and enough interior capacity. -/
theorem admissible (n : ℕ) (hn : 1 ≤ (n:ℝ)) (hne : (n:ℝ) ≤ S)
    (hv : v ≤ n) (hr : 0 ≤ r) (hrv : r ≤ v) (hf : 0 ≤ f) (hf' : f ≤ 1)
    (hδ : 0 < δ) (hd : 4 * √S * δ ≤ 1) (hy : 0 ≤ y) :
    0 < energy n y f δ ∧
    mass n v r f δ = energy n y f δ + mass ((n:ℝ)-1) (v-1) (r-y) f δ ∧
    (8:ℝ)^n ≤ exp (mass n v r f δ ^ 2) := by
  have h := scale_bound hne hδ.le hd
  exact ⟨positive_emission hn hy hf' hδ.le h, step _ _ _ _ _ _,
    capacity n (mass_bounds (Nat.cast_nonneg n) hv (fluctuation hr hrv hf hf') hδ.le h).1⟩

theorem bulk_bias (hb : 0 < b) (hS : b^2 ≤ S) (hs : 0 ≤ s) (hle : s ≤ S)
    (ht : S - s ≤ b) (hv : v ≤ b) (hr : 0 ≤ r) (hrv : r ≤ v)
    (hf : 0 ≤ f) (hf' : f ≤ 1) :
    |upper (2 * mass s v r f (bulkGap S) * bulkGap S) - 1/3| ≤ 2 / b :=
  upper_bulk (bulk_exponent hb hS hs hle ht ((fluctuation hr hrv hf hf').trans hv))

theorem tail_bias (hb : 1 ≤ b) (hS : b^2 ≤ S) (hs : 0 ≤ s) (hle : s ≤ S)
    (hv : v ≤ s) (hr : 0 ≤ r) (hrv : r ≤ v) (hf : 0 ≤ f) (hf' : f ≤ 1) :
    |upper (2 * mass s v r f (tailGap S) * tailGap S) - 1/2| ≤ 2 / b := by
  obtain ⟨hd, hu⟩ := tail_scale (show 1 ≤ S by nlinarith)
  have h := mass_bounds hs hv (fluctuation hr hrv hf hf') hd.le (scale_bound hle hd.le hu)
  apply upper_tail
  exact tail_exponent (by linarith : 0 < b) hS ((by positivity : 0 ≤ 7/4 * √s).trans h.1)
    (h.2.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hle) (by norm_num)))

/-- Add the without-replacement, rounding and temperature errors of
all touched blocks. The estimate does not depend on their number. -/
theorem sum_bound {I : Type} [Fintype I] (j L : I → ℝ) (k : ℝ)
    (hb : 0 < b) (hj : ∀ i, 0 ≤ j i) (hle : ∀ i, j i ≤ k)
    (hL : ∀ i, b ≤ L i) (hk : ∑ i, j i = k) :
    ∑ i, (j i * (j i + 1) / (2 * L i) + 2 * j i / b) ≤
      (k * (k + 1) + 4*k) / (2*b) := by
  calc
    _ ≤ ∑ i, j i * ((k + 1) / (2*b) + 2/b) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := hj i
      have hk₀ : 0 ≤ k := hi.trans (hle i)
      have h₁ : j i * (j i + 1) / (2 * L i) ≤ j i * (k + 1) / (2*b) := by
        gcongr
        · exact hle i
        · exact hL i
      exact (add_le_add h₁ (le_refl (2 * j i / b))).trans_eq (by ring)
    _ = _ := by rw [← Finset.sum_mul, hk]; ring

end
end Theory.PolarizedShell
