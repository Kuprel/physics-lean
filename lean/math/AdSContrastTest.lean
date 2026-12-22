import math.AdSFrozenContrast

/-!
# The dyadic speed test for U32

There is no need to observe either A or δ separately. The overall
choice of clock cancels from the speed ratio on a single time slice.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Set Real

theorem small_radius {x : ℝ} (a : 0 < x) (b : x ≤ 1) : x ∈ interiorRadius :=
  ⟨a,by linarith only [b,pi_gt_three]⟩

theorem speed_criterion : UnsolvedTargets.nonlinearAdSConcentration ↔
    ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R →
      ∃ T : ℝ, 0 < T ∧ ∃ s : Evolution, s.solves T ∧ smallScalar s k ε ∧
        ∃ x : ℝ, 0 < x ∧ x < ε ∧ 4*x ≤ 1 ∧ R*s.speed (T,x) < s.speed (T,2*x) := by
  constructor
  · intro claim k ε e R r
    let v := min (min (ε/4) (1/16)) (3/(4*R))
    have g : 0 < v := by unfold v; positivity
    obtain ⟨T,t,s,h,b,x,p,w⟩ := claim (max k 2) v g
    have j : v ≤ ε/4 := le_trans (min_le_left _ _) (min_le_left _ _)
    have z : v ≤ 1/16 := le_trans (min_le_left _ _) (min_le_right _ _)
    have u := right_mem_Icc.mpr t.le
    have a := near_center h u p b (le_max_right _ _) g (w.trans_le (by linarith only [z]))
    refine ⟨T,t,s,h,fun y hy i hi => ((b y hy).2 i (hi.trans (le_max_left _ _))).trans
      (by linarith only [e,j]),x,p.1,by linarith only [a,j],by linarith only [a,z],?_⟩
    exact outsize h u p r (w.trans_le (min_le_right _ _)) (small_radius
      (by linarith only [p.1]) (by linarith only [a,z,p.1]))
  intro claim k ε e
  obtain ⟨T,t,s,h,b,x,l,_,m,g⟩ := claim (max k 2) (min ε (1/30)) (by positivity)
    (exp (log (16*2^2)/ε)) (exp_pos _)
  have u := automatic h t.le b (le_max_right _ _) (by positivity) (min_le_right _ _)
  have p := small_radius l (by linarith only [m])
  have q : 2*x ∈ interiorRadius := small_radius (by positivity) (by linarith only [m])
  obtain ⟨y,j,v⟩ := speed_witness h (right_mem_Icc.mpr t.le) p q (L := 2)
    (by linarith only [l]) (by linarith only [m]) le_rfl e g
  exact ⟨T,t,s,h,fun z hz => ⟨(u z hz).1,fun i hi =>
    (b z hz i (hi.trans (le_max_left _ _))).trans (min_le_left _ _)⟩,
    y,between p q (Ioo_subset_Icc_self j),v⟩

end
end Theory.AdSConcentration
