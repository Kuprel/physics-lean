import FromAxioms.LightFrontFock

/-!
# Second quantization of geometric translations and boosts

We identify the product dynamics on every coherent vector, for real
translation parameters of either sign. The shifted boost is the action
of the vacuum modular group by the modular graph theorem.
-/
namespace FromAxioms.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open WedgeWave WedgeTest WedgeCorrelation LightFrontShell ModularStrip

open ScalarPlane CyclicIsometry

variable {m : ℝ} {C : Cut}

theorem pairing (q : Split m C.space) (f : Test × Test) :
    q.vector f = C.coherent (q.packet f) := rfl

theorem induced (q : Split m C.space)
    (V : States C.space ≃ₗᵢ[ℂ] States C.space) (A : One →ₗᵢ[ℂ] One)
    (h : ∀ f, V (q.vector f) = C.coherent (A (q.packet f))) (x : One) :
    V (C.coherent x) = C.coherent (A x) := by
  apply V.symm.injective
  rw [V.symm_apply_apply]
  apply sub_eq_zero.mp
  apply q.total
  intro f
  rw [inner_sub_right,← V.inner_map_map (q.vector f) (V.symm _),
    V.apply_symm_apply,h,pairing,C.coherent_inner,C.coherent_inner,
    LinearIsometry.inner_map_map,LinearIsometry.inner_map_map,LinearIsometry.inner_map_map,sub_self]

namespace Region

variable (B : Region) (C : Cut) (m : ℝ)

def motion := NullPatch.motion (vacuum m) (vacuum m) (B.split C m).product

theorem translated_forward (r : ℝ≥0) (x : One) :
    (B.motion C m).Z r (C.coherent x) = C.coherent ((B.step r).T x) := by
  refine induced (B.split C m) _ (B.step r).T.toLinearIsometry ?_ x
  rintro ⟨f,g⟩
  change NullPatch.translation (vacuum m) (B.split C m).product r ((B.split C m).vector (f,g)) =
    C.coherent ((B.step r).T (B.pair C m (f,g)))
  rw [← Split.product_pair,NullPatch.translate_pair,NullWedge.positive,Split.product_pair,
    B.forward]
  rfl

theorem translated (r : ℝ) (x : One) :
    (B.motion C m).Z r (C.coherent x) = C.coherent ((B.step r).T x) := by
  rcases le_total 0 r with h|h
  · exact B.translated_forward C m ⟨r,h⟩ x
  let b : ℝ≥0 := ⟨-r,neg_nonneg.mpr h⟩
  apply ((B.motion C m).Z b).injective
  rw [CutEntropy.Motion.group,show (b:ℝ)+r = 0 from neg_add_cancel r,
    CutEntropy.Motion.origin,translated_forward,show (b:ℝ) = -r from rfl,
    step_inverse,LinearIsometryEquiv.symm_apply_apply]

theorem boosted_state (t : ℝ) (x : One) :
    (B.motion C m).M t (C.coherent x) = C.coherent (C.boostAt t x) := by
  refine induced (B.split C m) _ (C.boostAt t) ?_ x
  rintro ⟨f,g⟩
  change (NullPatch.boost (vacuum m) (vacuum m) (B.split C m).product).U t
    ((B.split C m).vector (f,g)) = C.coherent (C.boostAt t (B.pair C m (f,g)))
  rw [← Split.product_pair,NullPatch.boost_pair,WedgeGroup.vacuum_vector,
    WedgeGroup.vacuum_vector,Split.product_pair,B.boosted]
  rfl

theorem vacuum_boost (r t : ℝ) (x : One) :
    (B.motion C m).about r t (C.coherent x) =
      C.coherent ((B.moveBy C r).boostAt t x) := by
  rw [CutEntropy.Motion.about,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply,translated,boosted_state,translated,moved_boost]

theorem vacuum_action (r : ℝ) (x w : States C.space) :
    VacuumAlgebra.modular (C.coherent 0)
      ((B.split C m).left r).commutant x w ↔
      ∀ a, Boundary (fun t => ⟪a,(B.motion C m).about r t x⟫_ℂ)
        (fun t => ⟪a,(B.motion C m).about r t w⟫_ℂ) := by
  have e : (B.split C m).product.pair (vacuum m).Ω (vacuum m).Ω = C.coherent 0 :=
    Subtype.ext (B.split C m).vacuum_eq
  rw [← e,Split.left,NullPatch.left,VonNeumannAlgebra.commutant_commutant]
  exact NullPatch.modular _ _ _ r x w

end Region

end
end FromAxioms.LightFront
