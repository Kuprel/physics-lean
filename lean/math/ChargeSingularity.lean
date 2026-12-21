import math.ChargeRatios

/-!
# Strict drops from a nonzero short-distance singularity

If every exponential rate worked the Laplace law would be concentrated
at zero. Such a constant function has no leading power singularity.
-/
namespace Theory.ChargeDecay
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace Classical


open LaplaceTests
variable {F : ℝ → ℝ}

theorem constant_of_all (p : Positive F) (h : ∀ m, Antitone (scaledDrop m F))
    {t : ℝ} (q : 0 < t) : F t = F 1 := by
  obtain ⟨μ,r⟩ := represent p
  have z (n : ℕ) : ∀ᵐ x ∂μ, x ∉ Ioo 0 (n:ℝ) := by
    rw [ae_iff]
    simpa only [Set.mem_ofPred_eq,not_not,Set.ofPred_mem_eq] using! scaled_gap r (h n)
  rw [r.value t q,r.value 1 one_pos]
  apply integral_congr_ae
  filter_upwards [r.support,ae_all_iff.mpr z] with x k e
  obtain ⟨n,l⟩ := exists_nat_gt x
  have w : x = 0 := k.eq_or_lt.elim Eq.symm fun v => (e n ⟨v,l⟩).elim
  simp [w]

theorem varies_of_short (p : Positive F) {d : ℕ} (u : d ≠ 0) {b : ℝ} (l : 0 < b)
    (v : Tendsto (fun t : ℝ => t^d * F t) (𝓝[>] 0) (𝓝 b)) : Varies F := by
  refine ⟨p,drop_pos p ?_⟩
  by_contra! w
  have z : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have a := (z.pow d).mul_const (F 1)
  rw [zero_pow u,zero_mul] at a
  apply l.ne
  apply tendsto_nhds_unique a
  refine v.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t f
  rw [constant_of_all p w f]

end
end Theory.ChargeDecay
