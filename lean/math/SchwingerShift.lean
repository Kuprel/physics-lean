import math.SchwingerVectors

/-!
# Ordered Euclidean tests and forward time translations

The vector of a joint test is independent of its product approximation.
This lets addition, scalar multiplication and forward translation pass
from compact products to the entire ordered test space.
-/
namespace Theory.SchwingerShift
open Filter Topology Finset

open BulkDistribution (Plane Test)
open SchwingerGrowth (Points Joint tensor)
open SchwingerBlocks (Fits W δ ρ dpos small wpos)
open SchwingerPositive (Future)

open scoped InnerProductSpace SchwartzMap
noncomputable section
section
variable {k : ℕ} {t : ℝ} {P Q : Joint k}

def pull (a : Plane) (F : Points k → ℝ) (x : Points k) := F (fun i => x i - a)

def move (a : Plane) (P : Joint k) := SchwartzMoves.move (fun _ => a) P

theorem weight (a : Plane) (x : Points k) :
    W (fun i => x i - a) ≤ ((1+‖a‖)^4)^k * W x := by
  have b (z : Plane) : ρ (z-a) ≤ (1+‖a‖)^4 * ρ z := by
    rw [ρ,ρ,← div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity),
      ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith only [norm_le_norm_sub_add z a,mul_nonneg (norm_nonneg a) (norm_nonneg (z-a))]
  simpa only [W,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod₀ (s := univ) (f := fun i => ρ (x i-a))
      (fun _ _ => (SchwingerBlocks.pos _).le) (fun i _ => b (x i))

end

open PowerClustering (gauss)
variable {k : ℕ} {t : ℝ}

def ordered (x : Points k) :=
  (∀ i, 0 < (x i).1) ∧ StrictMono (fun i => (x i).1)

/-- Joint Schwartz functions vanishing outside the open ordered chamber. -/
def source (k : ℕ) : Submodule ℝ (Joint k) where
  carrier := {P | ∀ x, ¬ ordered x → P x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' {P Q} a b x h := by
    change P x + Q x = 0
    rw [a x h,b x h,zero_add]
  smul_mem' c P a x h := by
    change c * P x = 0
    rw [a x h,mul_zero]

theorem future (P : source k) : Future P.val :=
  fun x e => (show ordered x from by_contra fun h => e (P.property x h)).1

def cost (P : Joint k) := SchwartzMoves.cost (4*k) 0 P

theorem costs (P : Joint k) (z : Points k) : |P z| ≤ cost P * W z := by
  have h := SchwartzMoves.weight (4*k) 0 P z
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
  refine (le_mul_of_one_le_left (abs_nonneg _) (SchwingerBlocks.radial z)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right h (wpos _).le

def push (a : Plane) (u : 0 ≤ a.1) (P : source k) : source k := by
  refine ⟨move a P.val,fun x e => P.property (fun i => x i - a) (fun h => e ?_)⟩
  refine ⟨fun i => ?_,fun i j p => ?_⟩
  · exact u.trans_lt (sub_pos.mp (h.1 i))
  exact (sub_lt_sub_iff_right a.1).mp (h.2 p)

end
end Theory.SchwingerShift
