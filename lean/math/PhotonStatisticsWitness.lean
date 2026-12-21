import math.PhotonStatisticsThree
import math.DropletFourBounds

/-!
# Passing all adjacent tests and failing four ratios with a quarter relative error
-/
namespace Theory.PhotonStatistics
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical
open UnsolvedTargets.DropletProbe (moment)
open Droplet.MomentFit (Law)

open Droplet.MomentFit
variable {P : ℕ → ℝ} {X Y U V : ℝ}

theorem forced_cubic (y : 0 < Y) (v : 0 < V) (k : possible 4 1 3 X Y U V) :
    feasibleRatios (X/Y) (U/V) := by
  obtain ⟨P,d,z,_,h⟩ := k
  obtain ⟨μ,l,e⟩ := lift d z
  have g : SymmetricMoments.readings μ 4 1 3 X Y U V := by
    unfold SymmetricMoments.readings
    simp_rw [e]
    exact h
  obtain ⟨u,r⟩ := (SymmetricMoments.remove_gains l y v).mp g
  have a := l.pos 1
  have b := l.pos 7
  have c := l.cubic_square 1 1
  rw [u,r,feasibleRatios]
  change (moment μ 3*moment μ 5/(moment μ 1*moment μ 7)) *
    (4*(moment μ 3*moment μ 5/(moment μ 1*moment μ 7))-
      3*(moment μ 4^2/(moment μ 1*moment μ 7)))^2 ≤ (moment μ 4^2/(moment μ 1*moment μ 7))^2
  norm_num at c
  field_simp
  linarith only [c]

theorem quarter_error (a : within (1/4) X (57/3641)) (b : within (1/4) Y (3641/57))
    (c : within (1/4) U (65/32769)) (d : within (1/4) V (32769/65)) :
    ¬possible 4 1 3 X Y U V := by
  have f : 0 < Y := lt_of_lt_of_le (by norm_num) b.1
  have g : 0 < U := lt_of_lt_of_le (by norm_num) c.1
  have h : 0 < V := lt_of_lt_of_le (by norm_num) d.1
  have u := ratio_lower (by norm_num) (by norm_num) f (by norm_num) (by norm_num) a b
  have v := ratio_upper (by norm_num) (by norm_num) (by norm_num) (by norm_num) c d
  exact fun k => infeasible (by norm_num) (div_pos g h) u v (by norm_num) (by norm_num)
    (forced_cubic f h k)

theorem beyond_adjacent :
    ∃ P, HasSum P 1 ∧ (∀ j, 0 < P j) ∧ strict P ∧
      (∀ m p r q, 0 < p → 0 < r → 0 < q →
        firstThree m p r q (data P (m+q)/data P m) (data P (m+p+q)/data P (m+p))
          (data P (m+p+r+q)/data P (m+p+r))) ∧
      reports P 4 1 3 (57/3641) (3641/57) (65/32769) (32769/65) ∧
      ∀ X Y U V, within (1/4) X (data P 3/data P 1) → within (1/4) Y (data P 7/data P 5) →
        within (1/4) U (data P 4/data P 1) → within (1/4) V (data P 7/data P 4) →
        ¬possible 4 1 3 X Y U V := by
  obtain ⟨P,Z,s,p,z,e⟩ := normalize 4 (show (1:ℝ) < 8 by norm_num)
    (show (0:ℝ) < 64 by norm_num)
  have h := strict_of (by norm_num) (by norm_num) z e
  have u (j k) : data P j/data P k = folded 4 8 64 j/folded 4 8 64 k := by
    rw [e,e,div_div_div_cancel_right₀ z.ne']
  refine ⟨P,s,p,h,fun m _ _ _ a b c => any_three p h a b c m,
    ⟨1,1,zero_lt_one,zero_lt_one,?_,?_,?_,?_⟩,?_⟩
  · norm_num [u,folded]
  · norm_num [u,folded]
  · norm_num [u,folded]
  · norm_num [u,folded]
  intro X Y U V
  rw [u,u,u,u]
  norm_num [folded]
  exact quarter_error

end
end Theory.PhotonStatistics
