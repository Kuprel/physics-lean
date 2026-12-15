import FromAxioms.LittleCyclic

/-!
# Recognizing an irreducible action by one diagonal coefficient

An equality of coefficients on cyclic vectors gives equality of their
full Gram matrices, and the unitary extension intertwines every action.
-/

namespace FromAxioms.CyclicMatch
open LittleCyclic CyclicIsometry HaarOrbit Wigner
noncomputable section

variable {G H K : Type*} [Group G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def Matches (V : Unitary G H) (D : G →* Module.End ℂ K) :=
  ∃ T : H ≃ₗᵢ[ℂ] K, ∀ g x, T (V g x) = D g (T x)

theorem recognize {V : Unitary G H} (cyc : Cyclic V) (D : G →* Module.End ℂ K)
    (unit : ∀ g y, ‖D g y‖ = ‖y‖)
    (x : H) (nx : x ≠ 0) (y : K) (total : Total fun g => D g y)
    (coeff : ∀ g, inner ℂ x (V g x) = inner ℂ y (D g y)) : Matches V D := by
  let W (g : G) : K →ₗᵢ[ℂ] K := ⟨D g,unit g⟩
  have gram (g h : G) : inner ℂ (V g x) (V h x) = inner ℂ (D g y) (D h y) := by
    have a : V g (V (g⁻¹*h) x) = V h x := by
      change (V g * V (g⁻¹*h)) x = _
      rw [← map_mul,mul_inv_cancel_left]
    have b : D g (D (g⁻¹*h) y) = D h y := by
      rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel_left]
    rw [← a,← b,(V g).inner_map_map,coeff]
    exact ((W g).inner_map_map y (D (g⁻¹*h) y)).symm
  obtain ⟨F,law⟩ := extension _ _ (cyc x nx) gram
  have top : LinearMap.range F.toLinearMap = ⊤ :=
    full total F.isometry.isClosedEmbedding.isClosed_range (fun g => ⟨V g x,law g⟩)
  refine ⟨LinearIsometryEquiv.ofSurjective F (LinearMap.range_eq_top.mp top),fun g z => ?_⟩
  refine determine (cyc x nx) (A := F.comp (V g).toLinearIsometry)
    (B := (W g).comp F) ?_ z
  intro h
  change F ((V g * V h) x) = D g (F (V h x))
  rw [← map_mul,law,law,map_mul,Module.End.mul_apply]

omit [CompleteSpace K] in
theorem total_of_cyclic {m : ℝ} {p : Shell m} {D : Little p →* Module.End ℂ K}
    (c : SpinIrrep.Cyclic D) {y : K} (n : y ≠ 0) : Total (fun g => D g y) := by
  intro z orth
  apply c z y n
  intro g
  rw [← inner_conj_symm,orth,map_zero]

end
end FromAxioms.CyclicMatch
