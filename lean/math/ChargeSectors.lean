import math.ChargeWindows

/-!
# An exact joint charge sector captures the exponential rate

Doubled charges are integral. At radius at most one there are at most
(10 N² + 1)⁵ candidate five-tuples. This step uses no smoothing, ensemble
equivalence, or assumption on variation of adjacent multiplicities.
-/
namespace Theory.ChargeGrowth
noncomputable section
set_option autoImplicit false
open UnsolvedTargets AdSCharges Set Filter Real

variable {B : ℕ → Type*} (Q : ∀ N, B N → QuantumNumbers)

def mult (N : ℕ) (q : QuantumNumbers) := Nat.card {v // Q N v = q}

def box (N : ℕ) : Finset QuantumNumbers :=
  Fintype.piFinset (fun _ : Fin 5 => Finset.Icc (-5*(N:ℤ)^2) (5*(N:ℤ)^2))

def cost (N : ℕ) := (10*N^2+1)^5

theorem card_box (N : ℕ) : (box N).card = cost N := by
  rw [box,Fintype.card_piFinset_const,Int.card_Icc,cost]
  congr 1
  rw [show 5*(N:ℤ)^2 + 1 - -5*(N:ℤ)^2 = ((10*N^2+1 : ℕ) : ℤ) by push_cast; ring]
  exact Int.toNat_natCast _

variable {Q} {N : ℕ} {δ : ℝ}

theorem cheap {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ N in atTop, (cost N:ℝ) < growth ε N := by
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (65/ε))),eventually_ge_atTop 1] with N n p
  have k : 1 ≤ (N:ℝ) := by exact_mod_cast p
  have m := zero_lt_one.trans_le k
  have v := mul_lt_mul_of_pos_right ((div_lt_iff₀ h).mp n) m
  rw [growth,cost]
  push_cast
  calc
    _ ≤ (11*(N:ℝ)^2)^5 := pow_le_pow_left₀ (by positivity) (by nlinarith only [k]) _
    _ < _ := by
      rw [← log_lt_iff_lt_exp (by positivity),log_pow,log_mul (by norm_num) (by positivity),log_pow]
      push_cast
      linarith only [v,log_le_self m.le,k,log_le_self (by norm_num : (0:ℝ) ≤ 11)]

end
end Theory.ChargeGrowth
