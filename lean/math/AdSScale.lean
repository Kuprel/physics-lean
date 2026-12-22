import math.AdSAnnulus

/-!
# Uniform control of short annuli at small radius

Constants below are deliberately elementary. The width estimates
compare the coordinate fraction θ with the change in sin²/cos⁴.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Set Filter Topology Real

variable {x y θ : ℝ}

theorem trig (p : x ∈ interiorRadius) (l : x ≤ 1) :
    1/2 ≤ cos x ∧ x/2 ≤ sin x := by
  have b : 1/2 ≤ cos x := by
    apply le_trans _ (one_sub_sq_div_two_le_cos (x := x))
    linarith only [pow_le_pow_left₀ p.1.le l 2]
  have c := le_tan p.1.le p.2
  rw [tan_eq_sin_div_cos,le_div_iff₀ (co p)] at c
  exact ⟨b,by linarith only [c,mul_le_mul_of_nonneg_left b p.1.le]⟩

theorem factor_upper (p : x ∈ interiorRadius) (l : x ≤ 1) :
    factor x ≤ 16*x^2 := by
  rw [factor,div_le_iff₀ (pow_pos (co p) _)]
  have d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
    (trig p l).1 4) (by positivity : 0 ≤ 16*x^2)
  linarith only [d,pow_le_pow_left₀ (sn p).le (sin_le p.1.le) 2]

theorem factor_slope (p : x ∈ interiorRadius) (l : x ≤ 1) :
    x ≤ drift x * factor x ∧ drift x * factor x ≤ 128*x := by
  have c := co p
  have v := sn p
  have g : drift x * factor x = (2+2*sin x^2)*sin x / cos x^5 := by
    rw [drift,factor]
    field_simp
  rw [g,le_div_iff₀ (pow_pos c _),div_le_iff₀ (pow_pos c _)]
  obtain ⟨a,b⟩ := trig p l
  have u := p.1
  constructor
  · have e := mul_le_of_le_one_right u.le (pow_le_one₀ c.le (cos_le_one x) (n := 5))
    linarith only [e,b,pow_nonneg v.le 3]
  have e := mul_le_mul_of_nonneg_right (pow_le_one₀ v.le (sin_le_one x) (n := 2)) v.le
  have f := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) a 5)
    (by positivity : 0 ≤ 128*x)
  linarith only [e,f,sin_le u.le]

def innerRadius (θ x : ℝ) := (1-θ)*x

theorem shell (p : x ∈ interiorRadius) (a : 0 < θ) (b : θ ≤ 1/2) :
    innerRadius θ x ∈ interiorRadius ∧ innerRadius θ x < x ∧ x/2 ≤ innerRadius θ x := by
  have l : x/2 ≤ innerRadius θ x := by
    rw [innerRadius]
    linarith only [mul_le_mul_of_nonneg_right b p.1.le]
  have r : innerRadius θ x < x := mul_lt_of_lt_one_left p.1 (by linarith only [a])
  exact ⟨⟨(half_pos p.1).trans_le l,r.trans p.2⟩,r,l⟩

theorem width (p : x ∈ interiorRadius) (l : x ≤ 1) (a : 0 < θ) (b : θ ≤ 1/2) :
    θ/32 * factor x ≤ factor x - factor (innerRadius θ x) ∧
      factor x - factor (innerRadius θ x) ≤ (128*θ) * factor x := by
  obtain ⟨q,k,w⟩ := shell p a b
  obtain ⟨z,m,g⟩ := exists_hasDerivAt_eq_slope factor (fun y => drift y * factor y) k
    (fun _ v => (factor_deriv (between q p v)).continuousAt.continuousWithinAt)
    (fun _ v => factor_deriv (between q p (Ioo_subset_Icc_self v)))
  have d := sub_pos.mpr k
  obtain ⟨e,f⟩ := factor_slope (between q p (Ioo_subset_Icc_self m)) (m.2.le.trans l)
  have o := mul_le_mul_of_nonneg_right (w.trans (m.1.le.trans e)) d.le
  have r := mul_le_mul_of_nonneg_right (f.trans
    (mul_le_mul_of_nonneg_left m.2.le (by norm_num))) d.le
  rw [(eq_div_iff d.ne').mp g] at o r
  rw [show x - innerRadius θ x = θ*x by unfold innerRadius; ring] at o r
  constructor
  · linarith only [o,mul_le_mul_of_nonneg_left (factor_upper p l) a.le]
  linarith only [r,mul_le_mul_of_nonneg_left (factor_ge p) a.le]

end
end Theory.AdSConcentration
