import math.D3Lift
import math.ProjectiveSection

/-!
# Flux and the one-brane wave functions

A physical input here is the holomorphic polarization with the
Hermitian metric of the projective phase space. Allow any compatible
transition, without specifying its winding or bounding the degree of
the wave function.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open Complex Set

def Quantized (a : ℝ) (f : ℂ → ℂ) :=
  Differentiable ℂ f ∧ ∃ T, Compatible a T ∧ ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
    ∀ w : ℂ, w ≠ 0 → g w = T w * f w⁻¹

theorem integrality {a : ℝ} (ha : 0 ≤ a) :
    (∃ T, Compatible a T) → ∃ N : ℕ, a = N := by
  rintro ⟨T,h⟩
  obtain ⟨k,rfl⟩ := h.integral
  have hk : 0 ≤ k := by exact_mod_cast ha
  exact ⟨k.toNat,by exact_mod_cast (Int.toNat_of_nonneg hk).symm⟩

theorem standard (N : ℕ) : Compatible N (fun z : ℂ => z^N) := by
  refine ⟨by fun_prop,fun z hz => ?_⟩
  have e := lifted_metric N (log z)
  rwa [ofReal_natCast,exp_natCast_mul,exp_log hz] at e

theorem prequantizable {a : ℝ} (ha : 0 ≤ a) :
    (∃ T, Compatible a T) ↔ ∃ N : ℕ, a = N := by
  refine ⟨integrality ha,?_⟩
  rintro ⟨N,rfl⟩
  exact ⟨_,standard N⟩

variable {N : ℕ} {T f : ℂ → ℂ}

theorem Compatible.factor (h : Compatible N T) {w : ℂ} (e : w ≠ 0) :
    T w = T 1 * w^N := by
  have d := h.lift (log w)
  rwa [ofReal_natCast,exp_natCast_mul,exp_log e] at d

theorem chart_rule : Quantized N f ↔ Section N f := by
  constructor
  · rintro ⟨d,T,h,g,hg,e⟩
    have ne : T 1 ≠ 0 := norm_ne_zero_iff.mp (h.unit.symm ▸ one_ne_zero)
    refine ⟨d,fun w => g w / T 1,by fun_prop (disch := exact ne),fun w hw => ?_⟩
    dsimp only
    rw [e w hw,h.factor hw]
    field_simp
  rintro ⟨d,g,hg,e⟩
  exact ⟨d,_,standard N,g,hg,e⟩

theorem wavefunctions : Quantized N f ↔ ∃ a : Fin (N+1) → ℂ, express a = f := by
  rw [chart_rule]
  refine ⟨Section.expansion,?_⟩
  rintro ⟨a,rfl⟩
  exact holomorphic a

theorem power_allowed {k : ℕ} (h : k ≤ N) : Quantized N (fun z => z^k) := by
  rw [chart_rule]
  refine ⟨by fun_prop,fun z => z^(N-k),by fun_prop,fun w hw => ?_⟩
  dsimp only
  rw [inv_pow,pow_sub₀ _ hw h]

end
end Theory.Giant
