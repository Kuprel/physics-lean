import math.AdSInflow

/-!
# A sharper energy test at the minimum of the metric coefficient

A small minimum of A must occur at an interior stationary point. There
the radial constraint supplies another inverse factor of A in the scalar
energy, beyond the inverse square of the focusing radius.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Set Filter Topology Real

variable {s : Evolution} {T t x ε : ℝ} {k : ℕ}
  (h : s.solves T) (u : t ∈ Icc (0:ℝ) T)
include h u

theorem stationary_minimum (p : x ∈ interiorRadius) (b : s.A (t,x) < 1) :
    ∃ y ∈ interiorRadius, IsMinOn (fun z => s.A (t,z)) (Icc (0:ℝ) (π/2)) y ∧
      radial s.A t y = 0 ∧ s.A (t,y) ≤ s.A (t,x) := by
  have c : Continuous (fun z => s.A (t,z)) :=
    (smooth_A s).continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨y,q,a⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr pi_div_two_pos.le) c.continuousOn
  have w : s.A (t,y) ≤ s.A (t,x) := a (Ioo_subset_Icc_self p)
  have z := w.trans_lt b
  have r : y ∈ interiorRadius := by
    refine ⟨q.1.lt_of_ne ?_,q.2.lt_of_ne ?_⟩
    · intro e
      subst y
      exact (h t u).2.1.not_lt z
    intro e
    subst y
    exact (h t u).2.2.1.not_lt z
  exact ⟨y,r,a,(a.isLocalMin (Icc_mem_nhds r.1 r.2)).deriv_eq_zero,w⟩

theorem balance (p : x ∈ interiorRadius) (d : radial s.A t x = 0) :
    (sin x*cos x)^2 * s.A (t,x) * energy s (t,x) =
      (2+2*sin x^2)*(1-s.A (t,x)) := by
  have r := (constraints h u p).1
  rw [d,drift] at r
  have c := co p
  have a := sn p
  field_simp at r
  linarith only [r]

theorem stationary_energy (p : x ∈ interiorRadius) (d : radial s.A t x = 0)
    (b : s.A (t,x) < 1/2) :
    1 < x^2 * s.A (t,x) * energy s (t,x) := by
  have a := pos h u (Ioo_subset_Icc_self p)
  have e : 0 ≤ energy s (t,x) := by unfold energy; positivity
  have v := sn p
  have c := co p
  have z := pow_le_pow_left₀ (mul_pos v c).le
    ((mul_le_of_le_one_right v.le (cos_le_one x)).trans (sin_le p.1.le)) 2
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z a.le) e)
  rw [balance h u p d]
  have g := mul_nonneg (sq_nonneg (sin x)) (by linarith only [b] : 0 ≤ 1-s.A (t,x))
  linarith only [b,g]

theorem cubic (p : x ∈ interiorRadius) (a : s.small k ε) (b : 2 ≤ k)
    (q : 0 < ε) (v : ε ≤ 1/2) (d : s.A (t,x) < ε) :
    ∃ y ∈ interiorRadius, y < 4*ε ∧
      IsMinOn (fun z => s.A (t,z)) (Icc (0:ℝ) (π/2)) y ∧
      s.A (t,y) < ε ∧ 1/(16*ε^3) < energy s (t,y) := by
  obtain ⟨y,l,m,r,w⟩ := stationary_minimum h u p (by linarith only [v,d])
  have j := w.trans_lt d
  have f := near_center h u l a b q (j.trans_le v)
  refine ⟨y,l,f,m,j,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  have g := stationary_energy h u l r (j.trans_le v)
  have e : 0 ≤ energy s (t,y) := by unfold energy; positivity
  have o := mul_le_mul (pow_le_pow_left₀ l.1.le f.le 2) j.le
    (pos h u (Ioo_subset_Icc_self l)).le (sq_nonneg _)
  linarith only [g,mul_le_mul_of_nonneg_right o e]

end
end Theory.AdSConcentration
