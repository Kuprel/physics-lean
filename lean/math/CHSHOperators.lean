import math.CHSHCertification

/-!
# From self-adjoint involutions to the CHSH extraction
-/
namespace Theory.Rigidity
open Complex Filter
open scoped InnerProductSpace Topology ComplexConjugate Real
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H]
open ContinuousLinearMap

omit [CompleteSpace H] in
theorem reflects {T : H →L[ℂ] H} (ht : T^2 = 1) (u : H) : T (T u) = u := by
  rw [← mul_apply_eq_comp,← pow_two,ht,one_apply_eq_self]

def reflect (T : H →L[ℂ] H) (ht : T^2 = 1) (hs : star T = T) : H →ₗᵢ[ℂ] H where
  toLinearMap := T.toLinearMap
  norm_map' v := by
    change ‖T v‖ = ‖v‖
    have k := adjoint_inner_right T v (T v)
    rw [← star_eq_adjoint,hs,reflects ht] at k
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),k]

def side (Z X : H →L[ℂ] H) (hz : Z^2 = 1) (hx : X^2 = 1) (sz : star Z = Z)
    (sx : star X = X) : Side H :=
  ⟨reflect Z hz sz,reflect X hx sx,reflects hz,reflects hx⟩

variable {P Q R S : H →L[ℂ] H}

def alice (h : IsCHSHTuple P Q R S) : Side H :=
  side P Q h.A₀_inv h.A₁_inv h.A₀_sa h.A₁_sa

def bob (h : IsCHSHTuple P Q R S) : Side H :=
  side R S h.B₀_inv h.B₁_inv h.B₀_sa h.B₁_sa

theorem separated (h : IsCHSHTuple P Q R S) : Separated (alice h) (bob h) :=
  ⟨fun v => DFunLike.congr_fun h.A₀B₀_commutes v,
   fun v => DFunLike.congr_fun h.A₀B₁_commutes v,
   fun v => DFunLike.congr_fun h.A₁B₀_commutes v,
   fun v => DFunLike.congr_fun h.A₁B₁_commutes v⟩

theorem expectation (h : IsCHSHTuple P Q R S) (v : H) :
    score (alice h) (bob h) v = (⟪v,(P*R + P*S + Q*R - Q*S) v⟫_ℂ).re := by
  have move (T : H →L[ℂ] H) (e : star T = T) (w : H) : ⟪v,T w⟫_ℂ = ⟪T v,w⟫_ℂ := by
    simpa only [← star_eq_adjoint,e] using adjoint_inner_right T v w
  simp only [sub_apply,add_apply,
    mul_apply_eq_comp,inner_sub_right,inner_add_right,
    move P h.A₀_sa,move Q h.A₁_sa,add_re,sub_re]
  rfl

theorem certify {v : H} {δ : ℝ} (h : IsCHSHTuple P Q R S) (hv : ‖v‖ = 1)
    (hq : 2*√2 - (⟪v,(P*R + P*S + Q*R - Q*S) v⟫_ℂ).re ≤ δ) :
    ∃ u, Certified (alice h) (bob h) v u (bound δ) := by
  rw [← expectation h] at hq
  obtain ⟨u,_,z⟩ := robust (separated h) hv hq
  exact ⟨u,z⟩


end
end Theory.Rigidity
