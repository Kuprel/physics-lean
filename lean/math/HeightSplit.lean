import math.HeightCoefficient
import math.HeightCross

/-!
# Two emissions with the full intermediate state
-/
namespace Theory.Giant.Sea.Height
noncomputable section
set_option autoImplicit false
open MatrixOscillator CompletedFock Droplet.Multipole Filter Topology
open scoped InnerProductSpace ComplexConjugate
variable {N k a b : ℕ} [NeZero N]

theorem erase_smul (q : ℕ) (p : relative N) (z : ℂ) :
    erase q (z • p) = z • erase q p := by
  apply Subtype.ext
  exact map_smul (MatrixOscillator.lower id q (particlePower N q)) z p.val

theorem second (p : relative N) (h : k ≤ N) (d : a+b ≤ k) (u : 2 ≤ a) (v : 2 ≤ b) :
    let A := erase a (solve N (physical N k h))
    Tendsto (fun y : ℝ => (y:ℂ)^2 *
      (⟪particleVector N p,mode N b false y (particleVector N A)⟫_ℂ -
       ⟪particleVector N p,particleVector N (erase b A)⟫_ℂ)) atTop
      (𝓝 (changeAt N (k-a) b * ⟪particleVector N p,particleVector N (erase b A)⟫_ℂ)) := by
  dsimp only
  have r := (response p (show k-a ≤ N by omega) (by omega : b ≤ k-a) v).const_mul
    (amplitude N k a)
  simp only [giant_drop h (by omega : a ≤ k) (by omega),erase_smul,map_smul,inner_smul_right]
  rw [mul_left_comm (changeAt N (k-a) b)]
  apply r.congr'
  filter_upwards with y
  simp only [giant]
  ring

theorem both (p : relative N) (h : k ≤ N) (d : a+b ≤ k) (u : 2 ≤ a) (v : 2 ≤ b) :
    let A := erase a (solve N (physical N k h))
    Tendsto (fun y : ℝ => (y:ℂ)^2 *
      (⟪particleVector N p,mode N b false y (mode N a false y (giant N k h))⟫_ℂ -
       ⟪particleVector N p,particleVector N (erase b A)⟫_ℂ)) atTop
      (𝓝 ((changeAt N k a + changeAt N (k-a) b) *
        ⟪particleVector N p,particleVector N (erase b A)⟫_ℂ)) := by
  dsimp only
  have w := response (insert b p) h (by omega : a ≤ k) u
  have z := (w.add (second p h d u v)).add (residual p (solve N (physical N k h)) a b)
  rw [add_zero,insert_adjoint,← add_mul] at z
  apply z.congr'
  filter_upwards with y
  rw [giant,split_pair]
  simp only [insert_adjoint,mul_add]

theorem distant (h : k ≤ N) (d : a+b ≤ k) (u : 2 ≤ a) (v : 2 ≤ b) :
    particleVector N (erase b (erase a (solve N (physical N k h)))) =
      (amplitude N k a * amplitude N (k-a) b) • giant N (k-(a+b)) (by omega) := by
  rw [giant_drop h (by omega : a ≤ k) (by omega),erase_smul,
    giant_drop _ (by omega : b ≤ k-a) (by omega),map_smul,map_smul,smul_smul]
  simp only [Nat.sub_sub,giant]

end
end Theory.Giant.Sea.Height
