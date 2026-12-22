import physics.Kitaev457
import physics.KitaevRestoration

/-!
# Strict bounds on the first zero of the energy density

Adapted from [kitaev-bound v1.1.1](https://github.com/Kuprel/kitaev-bound/tree/d7f364286a9541c6ddc26dc9147a0b54c993e385/Kitaev/Upper).
Source sections in order are `Result`.
-/

open Matrix Filter Set Theory Theory.ManyBitPauli Theory.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### The two-sided bound in finite-ring variables -/

/-- The first zero exists, with no hypothesis on later phases. -/
theorem first_zero_strict :
    ∃ a : ℝ, 0.457 < a ∧ a < 1/2 - 1/10^6 ∧ densityE a = 0 ∧
      ∀ α : ℝ, 0 ≤ α → α < a → 0 < densityE α := by
  obtain ⟨a,h,_,z,p⟩ := Kitaev457.first_zero_gt_457
  obtain ⟨x,hx,lt,hz⟩ := zero_before_upper
  have e : a ≤ x := le_of_not_gt fun t => (p x hx t).ne' hz
  exact ⟨a,by norm_num at h ⊢; exact h,lt_of_le_of_lt e lt,z,p⟩

/-- Both strict endpoints in the original finite-ring language, with the final
implication limited to the first zero itself and the proved restoration interval. -/
theorem first_zero_target :
    ∃ a : ℝ, 0.457 < a ∧ a < upper ∧
      ∀ α : ℝ, α ∈ Icc 0 (1/2 : ℝ) →
        ∃ E : ℕ → ℝ, ∃ e : ℝ, (∀ n, ground (n+3) α (E n)) ∧
          Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧
          (α < a → 0 < e) ∧ (α = a ∨ upper ≤ α → e = 0) := by
  obtain ⟨a,h,k,z,p⟩ := first_zero_strict
  refine ⟨a,h,k,fun α ha =>
    ⟨ringE α,densityE α,ring_ground α,ring_limit ha,p α ha.1,?_⟩⟩
  rintro (rfl | u)
  · exact z
  · exact zero_interval ⟨u,ha.2⟩

/-- Every critical point with the single-transition property satisfies the strict bounds. -/
theorem critical_strict (a : ℝ)
    (h : ∀ α : ℝ, α ∈ Icc 0 (1 / 2 : ℝ) →
      ∃ E : ℕ → ℝ, ∃ e : ℝ, (∀ n, ground (n+3) α (E n)) ∧
        Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧
        (α < a → 0 < e) ∧ (a ≤ α → e = 0)) :
    0.457 < a ∧ a < 1/2 - 1/10^6 := by
  have k := (Kitaev457.critical_window a h).1
  have e : a ≤ pathLeft := by
    obtain ⟨E,e,g,l,p,_⟩ := h pathLeft ⟨path_pos.le,path_lt_half.le⟩
    have t := tendsto_nhds_unique l (path_restoration ⟨le_rfl,path_lt_half.le⟩ g)
    exact le_of_not_gt (fun v => (p v).ne' t)
  exact ⟨by norm_num at k ⊢; exact k,lt_of_le_of_lt e path_lt_upper⟩


end
end Theory.KitaevStrict
