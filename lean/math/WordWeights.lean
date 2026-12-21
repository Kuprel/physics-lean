import math.BilocalLadder

/-!
# Product weights of packet words

The norm of every leg occurs once in the majorant for an insertion
or removal. In a reconnection the product of the two contracted
norms and the weights of all surviving legs is unchanged. This keeps
estimates uniform in the initial packet, even for unbounded families.
-/
namespace Theory.WordWeights
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies SingletClusters SingletLoops
open SingletMinor (Slots)
open scoped InnerProductSpace

variable {k : ℕ} {H I : Type} [NormedAddCommGroup H]
  (x : I → H)

def cost (z : Fin 2 → I) := ‖x (z 0)‖ * ‖x (z 1)‖

def weight (p : Slots k → I) := ∏ i, ‖x (p i)‖

theorem cost_nonneg (z : Fin 2 → I) : 0 ≤ cost x z := by unfold cost; positivity

theorem nonneg (p : Slots k → I) : 0 ≤ weight x p := by unfold weight; positivity

theorem split (f : More k → ℝ) :
    (∏ j, f j) = f (0,0) * (f (0,1) * ∏ i, f (up i)) := by
  rw [← Equiv.prod_comp (draw k) f,Fintype.prod_option,Fintype.prod_option]
  rfl

theorem insert (z : Fin 2 → I) (p : Slots k → I) :
    weight x (prepend z p) = cost x z * weight x p := by
  rw [weight,split,cost,mul_assoc]
  rfl

variable (p : More k → I) (a : More k)

theorem closed_legs : ‖x (p a)‖ * ‖x (p (move a (0,1)))‖ * weight x (survivor p a) =
    weight x p := by
  unfold weight
  rw [← Equiv.prod_comp (peel k (a,none,1)) (fun i => ‖x (p i)‖),split,head,second]
  simp only [closed,Equiv.Perm.one_apply,mul_assoc]
  rfl

theorem open_legs (j : Slots k) :
    ‖x (p a)‖ * ‖x (p (move a (up j)))‖ * weight x (connect p a j) = weight x p := by
  unfold weight
  rw [← Equiv.prod_comp (peel k (a,some j,1)) (fun i => ‖x (p i)‖),split,head,second]
  simp only [open_edge,Equiv.Perm.one_apply,mul_assoc]
  rfl

variable [InnerProductSpace ℂ H]

theorem legs (z : Fin 2 → I) (u v : I) :
    ‖⟪x (z 0),x u⟫_ℂ * ⟪x (z 1),x v⟫_ℂ‖ ≤ cost x z * (‖x u‖ * ‖x v‖) := by
  rw [norm_mul,cost,mul_mul_mul_comm ‖x (z 0)‖]
  exact mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _) (norm_nonneg _)
    (by positivity)

theorem closing (z : Fin 2 → I) :
    ‖closeValue (tip x z) (x ∘ p) a‖ * weight x (survivor p a) ≤
      cost x z * weight x p := by
  refine (mul_le_mul_of_nonneg_right (legs x z (p a) (p (move a (0,1))))
    (nonneg x (survivor p a))).trans_eq ?_
  rw [mul_assoc,closed_legs]

theorem joining (z : Fin 2 → I) (j : Slots k) :
    ‖tieValue (tip x z) (x ∘ p) a j‖ * weight x (connect p a j) ≤
      cost x z * weight x p := by
  refine (mul_le_mul_of_nonneg_right (legs x z (p a) (p (move a (up j))))
    (nonneg x (connect p a j))).trans_eq ?_
  rw [mul_assoc,open_legs]

end
end Theory.WordWeights
