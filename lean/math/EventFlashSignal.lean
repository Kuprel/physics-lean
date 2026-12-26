import math.EventNormalPair
import math.EventAngularBands

/-!
# A probability readout triggered by arrivals

An arrival starts the aligned normal probe. The next one in the
same stream ends it. Use the unshifted preparation and negative
position output. Its probability stays appreciable for this test.
-/
namespace Theory.EventGeometry.Spherical.Normal
noncomputable section
open Real Set Orbital JacobiEvolution.Coupled

def signal (v t : ℝ) := exp (-(π*(v+(1-v)*sin (π/2-√v*t)^2)))

theorem read_signal (S : Site) {Q : Mat} (o : Aligned Q) (t : ℝ) :
    target (Full.sample (S.experiment Q) t) = signal S.vertical t := by
  have p : 0 < S.vertical := div_pos S.ha S.positive
  rw [(law S o t).other,signal,sin_pi_div_two_sub,drift,div_pow,sq_sqrt p.le,cos_sq']
  congr 1
  field_simp
  ring

def costLow (l : ℝ) :=
  3.1415*(0.0020549+(1-0.0020603)*(l-l^3/6)^2)

def costHigh (h : ℝ) :=
  3.1416*(0.0020603+(1-0.0020549)*(h-h^3/6+h^5/120)^2)

theorem cost_range {x v l h : ℝ}
    (p : 0.0020549 ≤ v) (q : v ≤ 0.0020603)
    (a : 0 ≤ l) (b : h ≤ 1) (m : l ≤ x) (n : x ≤ h) :
    costLow l ≤ π*(v+(1-v)*sin x^2) ∧ π*(v+(1-v)*sin x^2) ≤ costHigh h := by
  have r : 0 ≤ l-l^3/6 := by
    have w := pow_le_pow_left₀ a (m.trans (n.trans b)) 2
    nlinarith only [a,mul_le_mul_of_nonneg_right w a]
  have y := sin_le_sin_of_le_of_le_pi_div_two (by linarith only [a,pi_pos])
    (show x ≤ π/2 by linarith only [n,b,pi_gt_three]) m
  have z := sin_le_sin_of_le_of_le_pi_div_two (by linarith only [m,a,pi_pos])
    (show h ≤ π/2 by linarith only [b,pi_gt_three]) n
  have u := pow_le_pow_left₀ r ((sin_ge_sub_cube a).trans y) 2
  have w := pow_le_pow_left₀ (r.trans ((sin_ge_sub_cube a).trans y))
    (z.trans (sin_five (a.trans (m.trans n)))) 2
  have f := mul_le_mul (sub_le_sub_left q 1) u (sq_nonneg _) (by linarith only [q])
  have g := mul_le_mul (sub_le_sub_left p 1) w (sq_nonneg _) (by norm_num)
  exact ⟨mul_le_mul pi_gt_d4.le (add_le_add p f) (by positivity) pi_pos.le,
    mul_le_mul pi_lt_d4.le (add_le_add q g)
      (add_nonneg (by linarith only [p])
        (mul_nonneg (by linarith only [q]) (sq_nonneg _))) (by norm_num)⟩

theorem exponential {y a b L H : ℝ} (p : a ≤ y) (q : y ≤ b)
    (m : 0 ≤ a) (n : b ≤ 64) (r : L < (1-b/64)^64) (s : 1 < H*(a/64+1)^64) :
    L < exp (-y) ∧ exp (-y) < H := by
  have u := pow_le_pow_left₀ (show 0 ≤ 1-b/64 by linarith)
    (show 1-b/64 ≤ exp (-b/64) by linarith only [add_one_le_exp (-b/64)]) 64
  have v := pow_le_pow_left₀ (by positivity : 0 ≤ a/64+1) (add_one_le_exp (a/64)) 64
  rw [← exp_natCast_mul,show (↑(64:ℕ):ℝ)*(-b/64) = -b by norm_num;ring] at u
  rw [← exp_natCast_mul,show (↑(64:ℕ):ℝ)*(a/64) = a by norm_num;ring] at v
  have z : 0 < (a/64+1)^64 := by positivity
  have t : 0 < H := pos_of_mul_pos_left (zero_lt_one.trans s) z.le
  refine ⟨r.trans_le (u.trans (exp_le_exp.mpr (neg_le_neg q))),?_⟩
  rw [exp_neg,← one_div,div_lt_iff₀ (exp_pos _)]
  exact s.trans_le (mul_le_mul_of_nonneg_left (v.trans (exp_le_exp.mpr p)) t.le)

theorem signal_bounds {v t l h u w a b L H : ℝ}
    (p : 0.0020549 ≤ v) (q : v ≤ 0.0020603)
    (z : u < t) (j : t < w) (i : 0 ≤ u)
    (m : 0 ≤ l) (n : h ≤ 1)
    (x : l ≤ 3.1415/2-0.0454*w) (y : 3.1416/2-0.04533*u ≤ h)
    (e : a ≤ costLow l) (f : costHigh h ≤ b)
    (g : 0 ≤ a) (k : b ≤ 64) (r : L < (1-b/64)^64) (s : 1 < H*(a/64+1)^64) :
    L < signal v t ∧ signal v t < H := by
  have o : 0.04533 ≤ √v := (le_sqrt (by norm_num) (by linarith only [p])).mpr
    (by linarith only [p])
  have d : √v ≤ 0.0454 := sqrt_le_iff.mpr ⟨by norm_num,by linarith only [q]⟩
  have a₁ := mul_le_mul d j.le (i.trans z.le) (by norm_num)
  have a₂ := mul_le_mul o z.le i (sqrt_nonneg _)
  have b₁ : l ≤ π/2-√v*t := by linarith only [x,a₁,pi_gt_d4]
  have b₂ : π/2-√v*t ≤ h := by linarith only [y,a₂,pi_lt_d4]
  obtain ⟨v₁,v₂⟩ := cost_range p q m n b₁ b₂
  exact exponential (e.trans v₁) (v₂.trans f) g k r s

end
end Theory.EventGeometry.Spherical.Normal
