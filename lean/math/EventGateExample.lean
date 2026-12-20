import math.EventGateError

/-!
# A realization with room for the full measurement errors

At the radius-nine orbit of the unit Schwarzschild example even
the worst errors within the proposed log budget guarantee the
trigger.
-/
namespace Theory.EventGeometry.Spherical.Radial
noncomputable section
open Real Set Orbital Optics JacobiEvolution.Coupled

private theorem cosine_margin {x : ℝ} (h : 0 < x) (k : x < 1.015) :
    exp (-π*(1+2*cos x)) < exp (-2*π-0.16) := by
  have y := sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ 0.555 by linarith only [pi_pos])
    (show π/2-x ≤ π/2 by linarith only [h]) (by linarith only [k,pi_gt_d4])
  rw [sin_pi_div_two_sub] at y
  have z : 0.526 < cos x := by
    linarith only [y,sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 0.555)]
  rw [exp_lt_exp]
  linarith only [pi_gt_d4,mul_lt_mul_of_pos_left z pi_pos]

namespace Factor

variable {G : Exterior} (U : Factor G) (F : Flash G) (h : U.small F)
    {δ : ℝ} {Q B : Mat} {x y : Normal.PairRead}

theorem phase_margin (r : 27*G.A F.x ≤ G.A G.p) :
    √F.orbit.vertical*F.shorter < 1.015 := by
  have p := F.omega_pos
  have z := sqrt_le_sqrt r
  rw [sqrt_mul (by norm_num)] at z
  have s : (5.196:ℝ) ≤ √27 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  have w : 5.196*F.ω ≤ √(G.A G.p) := (mul_le_mul_of_nonneg_right s p.le).trans z
  rw [F.oscillator,Flash.shorter,← mul_assoc,div_mul_cancel₀ _ F.clock_pos.ne',
    ← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith only [w,mul_lt_mul_of_pos_left pi_lt_d4 p,p]

theorem robust_trigger (d : δ ∈ Icc (0:ℝ) (2*π)) (o : Normal.Aligned Q)
    (a : 27*G.A F.x ≤ G.A G.p) (j : ℕ)
    (r : Normal.Errors 0.04 (U.counterPair F h Q δ j) x) :
    Normal.ratio x < exp (-2*π-0.08) := by
  have w : 0 < √F.orbit.vertical := sqrt_pos.mpr (div_pos F.orbit.ha F.orbit.positive)
  obtain ⟨l,b⟩ := (U.delays F d).2.1 j
  have z := cosine_margin (mul_pos w l)
    ((mul_lt_mul_of_pos_left b w).trans (phase_margin F a))
  have v : Normal.ratio (U.counterPair F h Q δ j) < exp (-2*π-0.16) := by
    rw [counterPair,Normal.ratio_eq (Normal.positive_pair _ _ _),Normal.cosine_at _ o,U.vertical]
    exact z
  rw [show -2*π-0.08 = -2*π-0.16+2*0.04 by ring]
  exact r.lower (Normal.positive_pair _ _ _) v

theorem benchmark (d : δ ∈ Icc (0:ℝ) (2*π)) (o : Normal.Aligned Q) (a : Normal.Aligned B)
    (l : 27*G.A F.x ≤ G.A G.p)
    (r : Normal.Errors 0.04 (U.counterPair F h Q δ 2) x)
    (s : Normal.Errors 0.04 (U.coPair F h B δ 0) y) :
    Normal.ratio x < exp (-2*π-0.08) ∧ Normal.ratio y < exp (-π+0.08) :=
  let b := U.robust_trigger F h d o l 2 r
  ⟨b,U.finite_test F h d o a r s b⟩

end Factor

def plain := fixed vacuum 1 one_pos

theorem test_realized :
    ∃ h : plain.small exampleFlash, ∀ δ ∈ Icc (0:ℝ) (2*π), ∀ Q B : Mat,
      Normal.Aligned Q → Normal.Aligned B →
        let p := plain.counterPair exampleFlash h Q δ 2
        let q := plain.coPair exampleFlash h B δ 0
        (Normal.ratio p < exp (-2*π) ∧ Normal.ratio q < exp (-π)) ∧
        (∀ x y : Normal.PairRead, Normal.Errors 0.04 p x → Normal.Errors 0.04 q y →
          Normal.ratio x < exp (-2*π-0.08) ∧ Normal.ratio y < exp (-π+0.08)) := by
  have h : plain.small exampleFlash := by
    change 1*exampleFlash.orbit.q < 1
    rw [one_mul]
    exact exampleFlash.orbit.hsmall
  have u : 27*vacuum.A exampleFlash.x ≤ vacuum.A vacuum.p := by
    rw [exact_numbers.1]
    norm_num [vacuum]
  refine ⟨h,?_⟩
  intro δ d Q B o a
  have t := plain.common_trigger exampleFlash h d o
    (show 25*vacuum.A exampleFlash.x ≤ vacuum.A vacuum.p from
      by linarith only [u,vacuum.rising _ (vacuum.hp.trans exampleFlash.above).le]) 2
  exact ⟨⟨t,plain.four_ratios exampleFlash h d o a (n:=0) (by decide) t⟩,
    fun _ _ r s => plain.benchmark exampleFlash h d o a u r s⟩

end
end Theory.EventGeometry.Spherical.Radial
