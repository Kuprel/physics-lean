import math.WeylTransport

/-!
# The phase of a quantum implementation

In an irreducible regular Weyl system the Gaussian projection has rank one.
Two implementations of the same transformation differ by one phase on
the whole Hilbert space. Projecting a Gaussian vector onto the transported
Gaussian line never gives zero. This supplies a global phase convention.
-/

namespace Theory.Weyl.System
noncomputable section
open Complex MeasureTheory CyclicIsometry
open scoped InnerProductSpace Real ComplexConjugate

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {F : Frame V}
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace H]
  (S : System F H) {M : V ≃ₗ[ℝ] V}

theorem vacuum_character (hr : S.Regular) {u : H} (hu : S.projection u = u)
    (hn : ‖u‖ = 1) (z : V) : ⟪u,S.W z u⟫_ℂ = gaussian z := by
  have e := S.compression hr z u
  rw [hu] at e
  calc
    _ = ⟪u,S.projection (S.W z u)⟫_ℂ := by rw [← S.symmetric hr,hu]
    _ = _ := by rw [e,inner_smul_right,inner_self_eq_norm_sq_to_K,hn]; simp

theorem rank_one (hr : S.Regular) (hi : S.Irreducible) {u v : H}
    (hu : S.projection u = u) (hn : ‖u‖ = 1) (hv : S.projection v = v) :
    v = ⟪u,v⟫_ℂ • u := by
  apply sub_eq_zero.mp
  apply S.cyclic hi (show u ≠ 0 from fun h => by simp [h] at hn)
  intro a
  have e := S.compression hr a u
  rw [hu] at e
  calc
    _ = ⟪S.projection (S.W a u),v⟫_ℂ -
        ⟪u,v⟫_ℂ * ⟪S.projection (S.W a u),u⟫_ℂ := by
      rw [inner_sub_right,inner_smul_right,S.symmetric hr,S.symmetric hr,hu,hv]
    _ = 0 := by
      rw [e,inner_smul_left,inner_smul_left,inner_self_eq_norm_sq_to_K,hn]
      simp [mul_comm]

def normalized (u : H) : H := (‖u‖⁻¹ : ℂ) • u

omit [CompleteSpace H] in
theorem normalized_unit {u : H} (hu : u ≠ 0) : ‖normalized u‖ = 1 := by
  simp [normalized,norm_smul,norm_ne_zero_iff.mpr hu]

theorem normalized_fixed (hr : S.Regular) (u : H) :
    S.projection (normalized (S.projection u)) = normalized (S.projection u) := by
  rw [normalized,S.projection_smul,S.idempotent hr]

theorem projection_positive (hr : S.Regular) (h : Symplectic F M)
    {u : H} (hg : ∀ z, ⟪u,S.W z u⟫_ℂ = gaussian z) :
    0 < (⟪u,(S.relabel h).projection u⟫_ℂ).re := by
  let T := S.relabel h
  have hi := T.integrable_orbit (S.relabel_regular hr h) u
  let f := fun z => ⟪u,gaussian z • T.W z u⟫_ℂ
  have fi : Integrable f := hi.const_inner u
  have eq : (∫ z, f z) = ⟪u,T.projection u⟫_ℂ :=
    (innerSL ℂ u).integral_comp_comm hi
  have ev (z : V) : f z = gaussian z * gaussian (M z) := by
    unfold f
    rw [inner_smul_right]
    exact congrArg (gaussian z * ·) (hg (M z))
  have c : Continuous f :=
    continuous_const.inner (continuous_gaussian.smul (S.relabel_regular hr h u))
  have pos (z : V) : 0 < (f z).re := by
    rw [ev]
    have e (x : V) : gaussian x = ↑(Real.exp (-π/2 * ‖x‖^2)) := by
      simp [gaussian,ofReal_exp]
    rw [e,e,← ofReal_mul,ofReal_re]
    positivity
  change 0 < (⟪u,T.projection u⟫_ℂ).re
  rw [← eq,← RCLike.re_to_complex,← integral_re fi]
  exact integral_pos_of_integrable_nonneg_ne_zero (continuous_re.comp c) fi.re (fun z => (pos z).le)
    (pos 0).ne'

theorem projection_ne (hr : S.Regular) (h : Symplectic F M)
    {u : H} (hg : ∀ z, ⟪u,S.W z u⟫_ℂ = gaussian z) : (S.relabel h).projection u ≠ 0 := by
  intro hz
  have he := S.projection_positive hr h hg
  simp [hz] at he

theorem projection_transport (h : Symplectic F M) {U : H ≃ₗᵢ[ℂ] H} (hu : S.Implements M U)
    (v : H) : U (S.projection v) = (S.relabel h).projection (U v) := by
  unfold projection
  refine (U.toLinearIsometry.integral_comp_comm (μ := volume)
    (fun z => gaussian z • S.W z v)).symm.trans ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
    change U (gaussian z • S.W z v) = _
    rw [map_smul,hu]
    rfl)

theorem unit_vacuum [Nontrivial H] (hr : S.Regular) :
    ∃ u : H, ‖u‖ = 1 ∧ S.projection u = u := by
  obtain ⟨v,hv⟩ := S.nonzero hr
  exact ⟨_,normalized_unit hv,S.normalized_fixed hr v⟩

/-- The possible phases do not depend on which state is transported. -/
theorem phase_unique [Nontrivial H] (hr : S.Regular) (hi : S.Irreducible)
    (h : Symplectic F M) {U R : H ≃ₗᵢ[ℂ] H}
    (hu : S.Implements M U) (hr' : S.Implements M R) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, R x = c • U x := by
  obtain ⟨u,n,e⟩ := S.unit_vacuum hr
  have c := (S.relabel h).rank_one (S.relabel_regular hr h) (S.relabel_irreducible hi h)
    (u := U u) (v := R u) (by rw [← S.projection_transport h hu,e]) (by simp [n])
    (by rw [← S.projection_transport h hr',e])
  let z := ⟪U u,R u⟫_ℂ
  refine ⟨z,?_,?_⟩
  · simpa [norm_smul,n,z] using (congrArg norm c).symm
  let A : H →L[ℂ] H := R.toLinearIsometry.toContinuousLinearMap
  let B : H →L[ℂ] H := z • U.toLinearIsometry.toContinuousLinearMap
  have total := S.cyclic hi (show u ≠ 0 from fun h => by simp [h] at n)
  have eq : LinearMap.eqLocus A.toLinearMap B.toLinearMap = ⊤ := by
    apply full total (isClosed_eq A.continuous B.continuous)
    intro a
    change R (S.W a u) = z • U (S.W a u)
    rw [hr',hu,c,map_smul]
  intro x
  exact show x ∈ LinearMap.eqLocus A.toLinearMap B.toLinearMap from eq.symm ▸ Submodule.mem_top

end
end Theory.Weyl.System
