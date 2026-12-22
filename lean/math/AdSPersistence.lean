import math.AdSDelayBand

/-!
# U32 as sustained concentration in a fixed annulus

For every prescribed small threshold η and every R, an entire annulus
of width ηx/16 stays below η for the last 2Rx units of boundary time.
The starting radius can be chosen arbitrarily small. The same evolution
and the same annulus work for every point of the resulting rectangle.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Set Real

theorem persistence_criterion : UnsolvedTargets.nonlinearAdSConcentration ↔
    ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → η ≤ 1/2 → ∀ R : ℝ, 0 < R →
      ∃ T : ℝ, 0 < T ∧ ∃ s : Evolution, s.solves T ∧ s.small k ε ∧
        ∃ x : ℝ, 0 < x ∧ x < ε ∧ 8*x ≤ 1 ∧ ∃ a ∈ Ioo (0:ℝ) T,
          boundaryTime s T - boundaryTime s a = 2*R*x ∧
          ∀ t ∈ Icc a T, ∀ y ∈ band x η, s.A (t,y) < η := by
  constructor
  · intro claim k ε e η b m R q
    let v := min (min (ε/4) (1/32)) (η/4 * exp (-(8*R)))
    have g : 0 < v := by unfold v; positivity
    obtain ⟨T,t,s,h,j,x,p,w⟩ := claim (max k 2) v g
    have u : v ≤ ε/4 := le_trans (min_le_left _ _) (min_le_left _ _)
    have r : v ≤ 1/32 := le_trans (min_le_left _ _) (min_le_right _ _)
    have z := right_mem_Icc.mpr t.le
    have c := near_center h z p j (le_max_right _ _) g (w.trans_le (by linarith only [r]))
    refine ⟨T,t,s,h,fun y a => ⟨(j y a).1,fun i f =>
      ((j y a).2 i (f.trans (le_max_left _ _))).trans (by linarith only [u,e])⟩,x,p.1,
      by linarith only [c,u],by linarith only [c,r],?_⟩
    exact final_band h z p.1 (by linarith only [c,r]) b (by linarith only [m]) q
      (w.trans_le (min_le_right _ _)) j m
  intro claim k ε e
  let η := min ε (1/2)
  have b : 0 < η := lt_min e (by norm_num)
  have m : η ≤ 1/2 := min_le_right _ _
  obtain ⟨T,t,s,h,j,x,l,_,r,a,u,_,g⟩ := claim k ε e η b m 1 one_pos
  have w := band_left l b
  have p := (band_space l (by linarith only [l,r]) b (by linarith only [m]) w).1
  exact ⟨T,t,s,h,j,_,p,(g T (right_mem_Icc.mpr u.2.le) _ w).trans_le (min_le_left _ _)⟩

end
end Theory.AdSConcentration
