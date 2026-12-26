import math.FieldProducts

/-!
# Growth in the order of a scalar moment

For a product of d signed fields the 2k-th moment costs at most a
constant times (M k)^(d k). Comparing with the largest factor before
taking expectations keeps the exponent linear in the packet length.
-/
namespace Theory.PacketMoments
open BulkDistribution BulkState Finset PowerClustering

open FieldProducts (Packet)
noncomputable section

theorem gaussian {K : ℝ} (h : 0 ≤ K) (k : ℕ) :
    gauss K (k*2) ≤ (2*K*k)^k := by
  induction k with
  | zero => simp [gauss]
  | succ k ih =>
    rw [Nat.succ_mul,gauss,pow_succ]
    push_cast
    rw [mul_right_comm,mul_comm _ (gauss _ _)]
    refine mul_le_mul (ih.trans ?_) ?_ (by positivity) (by positivity)
    · gcongr
      linarith
    · nlinarith

def variance (f : Test) := (16*size f)*(16*size f+16*size f)

theorem nonneg (f : Test) : 0 ≤ variance f := by
  have := size_pos f
  unfold variance
  positivity

theorem pointwise {d : ℕ} (f : Fin d → ℝ) (k : ℕ) :
    (((∏ i, f i)^k)^2) ≤ 1 + ∑ i, (f i^(d*k))^2 := by
  by_cases b : (univ : Finset (Fin d)).Nonempty
  · obtain ⟨i,hi,h⟩ := exists_max_image univ (fun i => |f i|) b
    have a := prod_le_prod₀ (s := univ) (fun j _ => abs_nonneg (f j)) (g := fun _ => |f i|) h
    rw [prod_const,card_univ,Fintype.card_fin,← Finset.abs_prod] at a
    rw [← sq_abs,abs_pow]
    refine (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) a k) 2).trans ?_
    rw [← pow_mul _ d k,← abs_pow,sq_abs]
    exact le_add_of_nonneg_of_le zero_le_one
      (single_le_sum (f := fun j => (f j^(d*k))^2) (fun _ _ => sq_nonneg _) hi)
  simp [Finset.not_nonempty_iff_eq_empty.mp b]

end
end Theory.PacketMoments
