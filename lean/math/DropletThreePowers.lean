import math.DropletThreeLevels
import math.DropletStrictOrder
import math.DropletThreshold

/-!
# Three transitions never exclude a radial law below rank 26

Use the two-atom interpolation for a common order. If an order
occurs only once its gain can be chosen after fitting the others.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


variable {N k i j q r : ℕ} {s : Finset (ℕ × ℕ)}

theorem add_single (v : fits N s) (f : ∀ z ∈ s, z.2 ≠ q)
    (h : allowed N (insert (k,q) s)) : fits N (insert (k,q) s) := by
  obtain ⟨μ,g,l,m,p,e⟩ := v
  let b := moment μ (N-k+q) / moment μ (N-k)
  have pb : 0 < b := div_pos (m _).2 (m _).2
  have a := h (k,q) (Finset.mem_insert_self _ _)
  have t : 0 < target N k q := target_pos a.1 a.2.1 a.2.2.1 a.2.2.2
  refine ⟨μ,(fun n => if n = q then target N k q / b else g n),l,m,fun n => ?_,?_⟩
  · dsimp only
    split
    · exact div_pos t pb
    exact p _
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl|u
  · simp only [ite_true]
    exact div_mul_cancel₀ _ pb.ne'
  dsimp only
  rw [ite_eq_right (f z u)]
  exact e z u

theorem ordered_three (hn : N < 26) (a : allowed N {(k,q),(i,q),(j,q)})
    (u : i < k) (v : j < i) : fits N {(k,q),(i,q),(j,q)} := by
  have k₁ := a (k,q) (by simp)
  have i₁ := a (i,q) (by simp)
  have j₁ := a (j,q) (by simp)
  dsimp only at k₁ i₁ j₁
  have o := target_pos k₁.1 k₁.2.1 k₁.2.2.1 k₁.2.2.2
  have b := target_lt hn k₁.2.2.1 k₁.1 i₁.2.1 u i₁.2.2.2 k₁.2.2.2
  have c := target_lt hn i₁.2.2.1 i₁.1 j₁.2.1 v j₁.2.2.2 i₁.2.2.2
  obtain ⟨A,g,m,w,x,y,z⟩ := interpolate (p:=k-i) (r:=i-j) (q:=q)
    o b c (by omega) (by omega) (by omega) (N-k)
  rw [show N-k+(k-i)=N-i by omega] at y z
  rw [show N-i+(i-j)=N-j by omega] at z
  refine realize m (g:=fun _ => g) (fun _ => w) ?_
  intro t ht
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact x
  · exact y
  exact z

theorem common_three (hn : N < 26) (a : allowed N {(k,q),(i,q),(j,q)})
    (x : k ≠ i) (y : k ≠ j) (z : i ≠ j) : fits N {(k,q),(i,q),(j,q)} := by
  have f (l m n : ℕ) (g : m < l) (h : n < m)
      (w : {(k,q),(i,q),(j,q)} = ({(l,q),(m,q),(n,q)} : Finset _)) :
      fits N {(k,q),(i,q),(j,q)} := by
    rw [w] at a ⊢
    exact ordered_three hn a g h
  rcases lt_or_gt_of_ne x with h|h
  · rcases lt_or_gt_of_ne z with l|l
    · exact f j i k l h (by ext; simp; tauto)
    rcases lt_or_gt_of_ne y with r|r
    · exact f i j k l r (by ext; simp; tauto)
    exact f i k j h r (by ext; simp; tauto)
  rcases lt_or_gt_of_ne y with l|l
  · exact f j k i l h (by ext; simp; tauto)
  rcases lt_or_gt_of_ne z with r|r
  · exact f k j i l r (by ext; simp; tauto)
  exact ordered_three hn a h r

end
end Theory.Droplet.MomentFit
