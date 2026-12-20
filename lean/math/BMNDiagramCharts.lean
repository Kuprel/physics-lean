import math.BMNDiagramProjective

/-!
# A bound that controls all singular corners of both charts
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

open Set

theorem outer_sector {a b c d : ℝ} (h : inside ((a,b),(c,d))) :
    Sector ((a,b),(c,d)) (tree 1 a b c d) (forest 1 a b c d) := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have u : tree 1 a b c d ≤ 8 := tree_upper (by simp) ha hb hc hd
  have a₀ : 0 < a := ha.1
  have b₀ : 0 < b := hb.1
  have c₀ : 0 < c := hc.1
  have d₀ : 0 < d := hd.1
  have ub : b ≤ tree 1 a b c d := by
    unfold tree
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_left (by positivity)
      (by linarith) |>.trans' (le_add_of_nonneg_right c₀.le)) (by positivity)
  have ud : d ≤ tree 1 a b c d := by
    unfold tree
    exact le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_right d₀.le (by linarith))
  have fac : a*c ≤ forest 1 a b c d := by
    unfold forest
    rw [one_mul]
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left b₀.le) a₀.le)
        (by positivity)) (by positivity)
  have fad : a*d ≤ forest 1 a b c d := by
    unfold forest
    rw [mul_comm a d,show d*a=d*1*a by ring]
    exact le_add_of_nonneg_of_le (by positivity) (by gcongr <;> linarith)
  have fbc : b*c ≤ forest 1 a b c d := by
    unfold forest
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity)
      (le_mul_of_one_le_right (by positivity) (by linarith))) (by positivity)
  refine ⟨by unfold tree; positivity,u,by unfold forest; positivity,
    common_lower a₀ b₀ c₀ d₀ ?_ ?_ ?_ ?_⟩
  · rw [show a*b*c=b*(a*c) by ring]
    exact mul_le_mul ub fac (by positivity) (by unfold tree; positivity)
  · rw [show a*b*d=b*(a*d) by ring]
    exact mul_le_mul ub fad (by positivity) (by unfold tree; positivity)
  · rw [mul_comm _ d]
    exact mul_le_mul ud fac (by positivity) (by unfold tree; positivity)
  · rw [mul_comm _ d]
    exact mul_le_mul ud fbc (by positivity) (by unfold tree; positivity)

theorem central_sector {a b c d : ℝ} (h : inside ((a,b),(c,d))) :
    Sector ((a,b),(c,d)) (tree a b c d 1) (forest a b c d 1) := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have u : tree a b c d 1 ≤ 8 := tree_upper ha hb hc hd (by simp)
  have a₀ : 0 < a := ha.1
  have b₀ : 0 < b := hb.1
  have c₀ : 0 < c := hc.1
  have d₀ : 0 < d := hd.1
  have t : a+b+c+d ≤ tree a b c d 1 := by
    rw [tree,one_mul]
    exact le_add_of_nonneg_left (by positivity)
  have f : (a+c)*(b+d) ≤ forest a b c d 1 := by
    rw [forest,one_mul]
    exact le_add_of_nonneg_left (by positivity)
  have fab : a*b ≤ forest a b c d 1 := le_trans (by gcongr <;> linarith) f
  have fcd : c*d ≤ forest a b c d 1 := le_trans (by gcongr <;> linarith) f
  have v : 0 < tree a b c d 1 := by unfold tree; positivity
  refine ⟨v,u,by unfold forest; positivity,common_lower a₀ b₀ c₀ d₀ ?_ ?_ ?_ ?_⟩
  · rw [mul_comm _ c]
    exact mul_le_mul (by linarith) fab (by positivity) v.le
  · rw [mul_comm _ d]
    exact mul_le_mul (by linarith) fab (by positivity) v.le
  · rw [mul_assoc]
    exact mul_le_mul (by linarith) fcd (by positivity) v.le
  · rw [mul_assoc]
    exact mul_le_mul (by linarith) fcd (by positivity) v.le

end
end Theory.PlaneWave.Diagram
