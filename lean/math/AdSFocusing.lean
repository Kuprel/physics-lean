import math.AdSInitialMass

/-!
# What any near-trapping solution in U32 must do

Small initial data of order two force small total mass. If A ever
falls below one half, it must happen within distance 4ε of the center.
Even closer to the center the scalar energy density must have exceeded
1/(8ε²). All statements concern the compact radial coordinate used in U32.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Set Filter Topology Real

variable {s : Evolution} {T t x ε K : ℝ} {k : ℕ}

theorem factor_ge (p : x ∈ interiorRadius) : x^2 ≤ factor x := by
  have c := co p
  calc
    _ ≤ tan x^2 := pow_le_pow_left₀ p.1.le (le_tan p.1.le p.2) 2
    _ ≤ tan x^2 / cos x^2 :=
      le_div_self (sq_nonneg _) (pow_pos c 2) (pow_le_one₀ c.le (cos_le_one x))
    _ = factor x := by rw [factor,tan_eq_sin_div_cos]; field_simp

theorem fourth (x : ℝ) : tan x^4 = factor x * sin x^2 := by
  rw [factor,tan_eq_sin_div_cos,div_pow]
  ring

theorem barrier (x : ℝ) (d : cos x ≠ 0) (K : ℝ) :
    HasDerivAt (fun y => K/4*tan y^4) (K*tan x^3*(1/cos x^2)) x := by
  apply (((hasDerivAt_tan d).pow 4).const_mul (K/4)).congr_deriv
  push_cast
  ring

variable (h : s.solves T)
include h

theorem compactness (u : t ∈ Icc (0:ℝ) T) (p : x ∈ interiorRadius)
    (q : 0 ≤ K) (b : ∀ y ∈ Ioo (0:ℝ) x, energy s (t,y) ≤ K) :
    1-s.A (t,x) ≤ K/4*sin x^2 := by
  have d (y : ℝ) (hy : y ∈ Icc (0:ℝ) x) := (cs ⟨hy.1,hy.2.trans_lt p.2⟩).ne'
  have g : mass s t x ≤ K/4*tan x^4 := by
    refine mass_compare h u p (B := fun y => K/4*tan y^4)
      (d := fun y => K*tan y^3*(1/cos y^2)) (by simp)
      (fun y hy => (barrier y (d y hy) K).continuousAt.continuousWithinAt)
      (fun y hy => barrier y (d y (Ioo_subset_Icc_self hy)) K) ?_
    intro y hy
    have z : y ∈ interiorRadius := ⟨hy.1,hy.2.trans p.2⟩
    have r := (coeff z).2.2
    have l : s.A (t,y) ≤ 1/cos y^2 := (A_le h u z).trans
      ((one_le_div (pow_pos (co z) 2)).mpr (pow_le_one₀ (co z).le (cos_le_one y)))
    have a := pos h u (Ioo_subset_Icc_self z)
    calc
      _ ≤ tan y^3 * s.A (t,y) * K := mul_le_mul_of_nonneg_left (b y hy) (by positivity)
      _ = K*tan y^3*s.A (t,y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left l (by positivity)
  rw [mass,fourth,mul_left_comm (K/4)] at g
  exact le_of_mul_le_mul_left g (coeff p).1

theorem large_inner_energy (u : t ∈ Icc (0:ℝ) T) (p : x ∈ interiorRadius)
    (a : s.A (t,x) < 1/2) :
    ∃ y ∈ Ioo (0:ℝ) x, 2 < energy s (t,y)*x^2 := by
  by_contra! bad
  have r := p.1
  have g := compactness h u p (K := 2/x^2) (by positivity)
    (fun y hy => (le_div_iff₀ (by positivity)).mpr (bad y hy))
  have e := pow_le_pow_left₀ (sn p).le (sin_le r.le) 2
  have l := g.trans (mul_le_mul_of_nonneg_left e (by positivity))
  rw [show (2:ℝ)/x^2/4*x^2 = 1/2 by field_simp; ring] at l
  linarith

theorem near_center (u : t ∈ Icc (0:ℝ) T) (p : x ∈ interiorRadius)
    (a : s.small k ε) (b : 2 ≤ k) (q : 0 < ε) (v : s.A (t,x) < 1/2) : x < 4*ε := by
  have r := (mass_le h u (Ioo_subset_Ico_self p)).trans
    (total_initial h (u.1.trans u.2) (scalar_small a) b q.le)
  have l : x^2*(1/2) < mass s t x :=
    (mul_le_mul_of_nonneg_right (factor_ge p) (by norm_num : (0:ℝ) ≤ 1/2)).trans_lt
      (mul_lt_mul_of_pos_left (by linarith only [v]) (coeff p).1)
  by_contra! e
  linarith only [l,r,pow_le_pow_left₀ (by positivity) e 2]

theorem concentration (u : t ∈ Icc (0:ℝ) T) (p : x ∈ interiorRadius)
    (a : s.small k ε) (b : 2 ≤ k) (q : 0 < ε) (v : s.A (t,x) < 1/2) :
    x < 4*ε ∧ ∃ y ∈ Ioo (0:ℝ) x, 1/(8*ε^2) < energy s (t,y) := by
  have r := near_center h u p a b q v
  obtain ⟨y,e,w⟩ := large_inner_energy h u p v
  refine ⟨r,y,e,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  have z : 0 ≤ energy s (t,y) := by unfold energy; positivity
  have l := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.1.le r.le 2) z
  linarith only [w,l]

omit h in
theorem necessary (claim : UnsolvedTargets.nonlinearAdSConcentration)
    (k : ℕ) (q : 0 < ε) (e : ε ≤ 1/2) :
    ∃ T : ℝ, 0 < T ∧ ∃ s : Evolution, s.solves T ∧ s.small k ε ∧
      0 < total s 0 ∧ total s 0 ≤ 8*ε^2 ∧
      ∃ x ∈ interiorRadius, x < 4*ε ∧ s.A (T,x) < ε ∧
        ∃ y ∈ Ioo (0:ℝ) x, 1/(8*ε^2) < energy s (T,y) := by
  obtain ⟨T,r,s,h,a,x,p,v⟩ := claim (max k 2) ε q
  have u := right_mem_Icc.mpr r.le
  obtain ⟨l,w⟩ := concentration h u p a (le_max_right _ _) q (v.trans_le e)
  have z : 0 < mass s T x := mul_pos (coeff p).1 (by linarith)
  refine ⟨T,r,s,h,?_,z.trans_le (mass_le h u (Ioo_subset_Ico_self p)),
    total_initial h r.le (scalar_small a) (le_max_right _ _) q.le,x,p,l,v,w⟩
  exact fun y hy => ⟨(a y hy).1,fun i hi => (a y hy).2 i (hi.trans (le_max_left _ _))⟩

end
end Theory.AdSConcentration
