import FromAxioms.ActionScale

/-!
# Collider response from a coupled heavy sector

The additional degrees of freedom satisfy B z = R y. Their feedback
into the light equation is E² L z. Assume a lower bound on B and a
bound on the product of the two mixing strengths. Derive the effective
operator, its bound, and existence and uniqueness of both fields.
No diagonalization or choice of eigenvectors is needed.
-/
namespace FromAxioms.HeavySector
open MassiveResponse ActionScale PlanckResponse Scales FirstOrderAction
open PalatiniVariation Curvature Matrix
noncomputable section

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (B : W →ₗ[ℝ] W) (L : W →L[ℝ] V) (R : V →L[ℝ] W)
    {P E : ℝ} (hp : 0 < P) (gap : ∀ z, P * ‖z‖ ≤ ‖B z‖) (mix : ‖L‖ * ‖R‖ ≤ 1)

omit [FiniteDimensional ℝ W] in
include hp gap in
theorem injective : Function.Injective B := by
  apply (injective_iff_map_eq_zero B).mpr
  intro z hz
  have h := gap z
  rw [hz,norm_zero] at h
  by_contra hn
  exact (mul_pos hp (norm_pos_iff.mpr hn)).not_ge h

include hp gap mix in
theorem eliminate :
    ∃ K : V →L[ℝ] V, ‖K‖ ≤ 1/P ∧ ∀ y, ∃ z, B z = R y ∧ K y = L z := by
  have hinj := injective B hp gap
  let U := LinearEquiv.ofBijective B ⟨hinj,LinearMap.surjective_of_injective hinj⟩
  let D := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hD (y : W) : B (D y) = y := U.apply_symm_apply y
  refine ⟨L.comp (D.comp R),?_,fun y => ⟨D (R y),hD _,rfl⟩⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  have h := gap (D (R y))
  rw [hD] at h
  calc
    _ ≤ ‖L‖ * ‖D (R y)‖ := L.le_opNorm _
    _ ≤ ‖L‖ * ((‖R‖ * ‖y‖) / P) := mul_le_mul_of_nonneg_left
        ((le_div_iff₀ hp).mpr (by rw [mul_comm]; exact h.trans (R.le_opNorm y))) (norm_nonneg _)
    _ = ‖L‖ * ‖R‖ * (‖y‖ / P) := by ring
    _ ≤ 1 * (‖y‖ / P) := mul_le_mul_of_nonneg_right mix (by positivity)
    _ = _ := by ring

variable [CompleteSpace V]

include hp in
theorem solve (K : V →L[ℝ] V) (hk : ‖K‖ ≤ 1/P) (he : E^2 < P) (x : V) :
    ∃! y, y = x + E^2 • K y := by
  let D (y : V) := x + E^2 • K y
  let q : NNReal := ⟨E^2/P,by positivity⟩
  have hd : ContractingWith q D := by
    refine ⟨show E^2/P < 1 from (div_lt_one hp).mpr he,LipschitzWith.of_dist_le_mul ?_⟩
    intro a b
    unfold D
    rw [dist_eq_norm_sub,add_sub_add_left_eq_sub,← smul_sub,← map_sub,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (sq_nonneg E),dist_eq_norm_sub]
    calc
      _ ≤ E^2 * (1/P * ‖a-b‖) := mul_le_mul_of_nonneg_left
        ((K.le_opNorm _).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))) (sq_nonneg E)
      _ = E^2/P * ‖a-b‖ := by ring
  exact ⟨hd.fixedPoint D,hd.fixedPoint_isFixedPt.symm,fun y hy => hd.fixedPoint_unique hy.symm⟩

def system (E : ℝ) (x : V) (w : V × W) :=
  w.1 = x + E^2 • L w.2 ∧ B w.2 = R w.1

include hp gap mix in
theorem unique (he : E^2 < P) (x : V) : ∃! w, system B L R E x w := by
  obtain ⟨K,hk,h⟩ := eliminate B L R hp gap mix
  obtain ⟨y,hy,uy⟩ := solve hp K hk he x
  obtain ⟨z,hz,hkz⟩ := h y
  refine ⟨(y,z),⟨hy.trans (by rw [hkz]),hz⟩,?_⟩
  rintro ⟨v,u⟩ ⟨hv,hu⟩
  change v = x + E^2 • L u at hv
  change B u = R v at hu
  obtain ⟨t,ht,hkt⟩ := h v
  have heq := injective B hp gap (hu.trans ht.symm)
  have hvy := uy v (by change v = x + E^2 • K v; rw [hkt,← heq]; exact hv)
  exact Prod.ext hvy (injective B hp gap (by change B u = B z; rw [hu,hz,hvy]))

section Collider

variable (k : Vec) (H : Tensor) (s : FirstOrder) (κ : ℝ) (F T : Mat 4 FirstOrder)
    (G : W →L[ℝ] Tensor) (J : Tensor →L[ℝ] W)

theorem collider (hH : ∀ i j, H i j = H j i) (hs : IsUnit s)
    (hv : Volume (waveD (E • k)) (waveConnection (E • k) H) s) (hT : Tᵀ = T)
    (stat : coupled (E • k) H s κ F T)
    (mass : ∀ z, planckSq * ‖z‖ ≤ ‖B z‖) (mixing : ‖G‖ * ‖J‖ ≤ 1)
    (he : E^2 ≤ (13600 * GeV)^2) :
    (∃! w, system B G J E (drive H κ F T) w) ∧
    ∀ w, system B G J E (drive H κ F T) w →
      ‖w.1 - E^2 • gravity k H‖ ≤ 1.31e-30 * ‖E^2 • gravity k H‖ := by
  have hp : 0 < planckSq := lt_of_le_of_lt (sq_nonneg _) planck_energy_value.1
  have hq : E^2 / planckSq < 1.3e-30 :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right he hp.le) lhc_suppression_value.2
  refine ⟨unique B G J hp mass mixing ((div_lt_one hp).mp (by linarith)) _,?_⟩
  intro w hw
  obtain ⟨K,hk,h⟩ := eliminate B G J hp mass mixing
  obtain ⟨z,hz,hkz⟩ := h w.1
  have heq := injective B hp mass (hz.trans hw.2.symm)
  apply collider_bound k H s κ F T E K w.1 hH hs hv hT stat _ hk he
  rw [hkz,heq]
  exact hw.1

end Collider
end
end FromAxioms.HeavySector
