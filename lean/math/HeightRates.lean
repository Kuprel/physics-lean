import math.HeightRemote
import math.HeightExpansion

/-!
# First-order expansions of both normalized paths
-/
namespace Theory.Giant.Sea.Height
noncomputable section
set_option autoImplicit false
open MatrixOscillator CompletedFock Droplet.Multipole Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {N k a b q : ℕ} [NeZero N]

theorem direct (h : k ≤ N) (d : q ≤ k) (u : 2 ≤ q) :
    Expansion (bulk h [q]) (far h q) (changeAt N k q) := by
  have t : Expansion (fun y => ⟪giant N (k-q) (by omega),
      mode N q false y (giant N k h)⟫_ℂ)
      ⟪giant N (k-q) (by omega),particleVector N (erase q (solve N (physical N k h)))⟫_ℂ
      (changeAt N k q) := response (solve N (physical N (k-q) (by omega))) h d u
  apply (t.div_const (scale h [q]:ℂ)).congr
  filter_upwards with y
  simp only [bulk,List.sum_cons,List.sum_nil,add_zero]
  rfl

theorem indirect (h : k ≤ N) (d : a+b ≤ k) (u : 2 ≤ a) (v : 2 ≤ b) :
    Expansion (bulk h [a,b]) (farPair h a b) (changeAt N k a + changeAt N (k-a) b) := by
  have t : Expansion (fun y => ⟪giant N (k-(a+b)) (by omega),
      mode N b false y (mode N a false y (giant N k h))⟫_ℂ)
      ⟪giant N (k-(a+b)) (by omega),
        particleVector N (erase b (erase a (solve N (physical N k h))))⟫_ℂ
      (changeAt N k a + changeAt N (k-a) b) :=
    both (solve N (physical N (k-(a+b)) (by omega))) h d u v
  apply (t.div_const (scale h [a,b]:ℂ)).congr
  filter_upwards with y
  simp only [bulk,List.sum_cons,List.sum_nil,add_zero]
  rfl

theorem either_absent (h : k ≤ N) (d : a+b ≤ k) (u : 2 ≤ a) (v : 2 ≤ b) :
    (far h (a+b) = 0 ↔ k-(a+b) = 1) ∧ (farPair h a b = 0 ↔ k-(a+b) = 1) := by
  have x : 2 ≤ a+b := by omega
  rw [shares h d u v,far_eq h d x,mul_eq_zero,or_iff_right (gain_ne u v (d.trans h)),
    extinguished h d x,and_self]

end
end Theory.Giant.Sea.Height
