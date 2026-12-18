import math.OperationalProperties
import math.StarGates
import math.SiteAxes
import math.QuantumLinks

/-!
# Probabilities in the coordinates determined by the experiment

Normalize the radius supplied by the bit theorem before applying the
separation rule. For two bits, fix one orientation for all the tests.
-/
namespace Theory.OperationalOdds
open Metric Set Matrix PartOnePremises BitChart Symmetries BallFromSymmetry
  ThreeDimensions Turns TwoBits PairFromModel QubitFromModel PairWigner
open scoped RealInnerProductSpace ComplexOrder
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : Set V}

/-- A single chart gives the odds of every affine test separating two states. -/
theorem probabilities_of_round {c : V} {r : ℝ}
    {T : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V))} (h : AffineBit.Round S c r T) :
    ∃ K : V ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)),
      K '' S = closedBall 0 1 ∧ ∀ f : V →ᵃ[ℝ] ℝ, (∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1) →
      ∀ n ∈ S, ∀ s ∈ S, f n = 1 → f s = 0 → ∀ x, f x = (1 + ⟪K n, K x⟫) / 2 := by
  have hr := h.positive
  let K := (AffineEquiv.vaddConst ℝ c).symm.trans
    (T.trans (LinearEquiv.smulOfNeZero ℝ _ r⁻¹ (inv_ne_zero hr.ne'))).toAffineEquiv
  have mem : ∀ s, s ∈ S ↔ ‖K s‖ ≤ 1 := by
    intro s
    have eq : K s = r⁻¹ • toCoordinates T c s := rfl
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,
      mul_one,← mem_closedBall_zero_iff,← h.ball]
    exact (toCoordinates T c).injective.mem_set_image.symm
  have image := (image_eq_closedBall_iff K S).mpr mem
  refine ⟨K,image,fun f hf n hn s hs a b x => ?_⟩
  obtain ⟨α,w,range,hf'⟩ := measurement_in_chart K S image f hf
  rw [hf'] at a b ⊢
  exact Connections.separating_measurement _ _ _ _ ((mem n).mp hn) ((mem s).mp hs) range a b _

/-- The measurement and path criteria give the same chart. -/
theorem probabilities {Q : Type*} (e : V →ᵃ[ℝ] PreparationRules.State Q) (he : Function.Injective e)
    (hmix : ∀ a ∈ e '' S, ∀ b ∈ e '' S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      PreparationRules.forgotten t a b ∈ e '' S)
    (h1 : FiniteShape S) (h4 : AffineBit.SmoothlyTransitive S)
    {M : Set ((V →L[ℝ] ℝ) × ℝ)} (h5 : AllMeasurements S M) (h3 : SureYesIsOneLevel S M) :
    ∃ K : V ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)),
      K '' S = closedBall 0 1 ∧ ∀ f : V →ᵃ[ℝ] ℝ, (∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1) →
      ∀ n ∈ S, ∀ s ∈ S, f n = 1 → f s = 0 → ∀ x, f x = (1 + ⟪K n, K x⟫) / 2 := by
  obtain ⟨c,r,T,h⟩ := ball_of_axioms e he hmix h1 h4 h5 h3
  exact probabilities_of_round h

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
  {F : ℕ → StateCount.System} (M : Model ρ S F H)

/-- The measurement theorem applies to the reconstructed pair in either port convention. -/
theorem pair_readings
    (extend : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K →
      SwapCnot.Extends (M.states K) (linearMaps (M.changes K)))
    (paths : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K →
      QuantumLinks.PairPaths (M.states K) (M.changes K)) :
    ∃ (K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)) (J : PairWigner.Chart), Coordinates M K ∧
      PairGates.Orientation J ∧ J '' M.states K = qubitPairs ∧
      ∀ f : Pair 2 →ᵃ[ℝ] ℝ, (∀ x ∈ M.states K, 0 ≤ f x ∧ f x ≤ 1) →
        ∃ E : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, E.PosSemidef ∧
          (1 - E).PosSemidef ∧ ∀ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
            X.trace = 1 → f (J.symm (blochPair X)) = (E * X).trace.re := by
  obtain ⟨n,K,hk⟩ := model_meets_pair_hypotheses M
  have hn : n = 2 := Nat.succ.inj (hk.three SphereRecovery.turns_from_transitivity)
  subst n
  have hr := QuantumLinks.reaches_of_paths (paths K hk)
    (weight_nonneg_of_products hk.products) hk.prepared
  obtain ⟨J,ho,hj⟩ := choose_chart (pair_of_coordinates M hk (extend K hk) hr)
  refine ⟨K,J,hk,ho,hj,fun f hf => ?_⟩
  apply PairStates.measurement_trace_rule (f.comp J.symm.toLinearMap.toAffineMap)
  intro x hx
  rw [← hj] at hx
  obtain ⟨v,hv,rfl⟩ := hx
  simpa using hf v hv

end
end Theory.OperationalOdds
