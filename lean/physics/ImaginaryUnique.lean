import math.ImaginaryUnique
import physics.ImaginaryAverages

/-!
# Uniqueness of the unitary group with given analytic generator

The bounded transform C parametrizes the endpoint pairs (Cx,x−Cx).
Each positive weighted sum of the two endpoints ranges over the
entire Hilbert space. Two successive midpoint pairings therefore
determine all real-time matrix elements.
-/
namespace Theory.ImaginaryTime
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Real Topology FourierTransform

open ModularStrip Stone StripIntegral
open scoped ComplexConjugate InnerProductSpace NNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U V : Flow H} {C : H →L[ℂ] H} {x : H}

theorem unique (p : Implements U C) (q : Implements V C) (t : ℝ) :
    U.U t = V.U t := by
  refine LinearIsometryEquiv.ext fun u => ext_inner_left ℂ fun v => ?_
  refine two_separate (matrix_bound U.strong u v) (matrix_bound V.strong u v) ?_ t
  intro θ φ
  obtain ⟨x,rfl⟩ := onto p φ u
  obtain ⟨y,rfl⟩ := onto p θ v
  obtain ⟨_,i⟩ := bridge (p x)
  obtain ⟨_,j⟩ := bridge (p y)
  obtain ⟨_,k⟩ := bridge (q x)
  obtain ⟨_,l⟩ := bridge (q y)
  rw [i.double j,k.double l]

/-- Equal imaginary endpoints force the entire orbit to be fixed. -/
theorem fixed (h : Imaginary U x x) (t : ℝ) : U.U t x = x := by
  let T : Flow H := ⟨fun _ => LinearIsometryEquiv.refl ℂ H,
    fun _ => rfl,fun _ _ _ => rfl,fun _ => continuous_const⟩
  have p (θ : ℝ) : ∃ u, combine θ u u = x ∧ Imaginary U u u := by
    let z := (scale θ : ℂ) + (scale θ : ℂ)⁻¹
    have nz : z ≠ 0 := by
      rw [show z = ↑(scale θ + (scale θ)⁻¹) by simp [z]]
      exact ofReal_ne_zero.mpr (add_pos (scale_pos _) (inv_pos.mpr (scale_pos _))).ne'
    refine ⟨z⁻¹ • x,?_,fun a => ?_⟩
    · rw [combine,← add_smul]
      exact smul_inv_smul₀ nz _
    simpa only [map_smul,inner_smul_right,smul_eq_mul] using Boundary.scale (h a) z⁻¹
  have e : ⟪x,U.U t x⟫_ℂ = ⟪x,T.U t x⟫_ℂ := by
    refine two_separate (matrix_bound U.strong x x) (matrix_bound T.strong x x) ?_ t
    intro θ φ
    obtain ⟨u,hu,r⟩ := p φ
    obtain ⟨v,hv,s⟩ := p θ
    have q (y : H) : Imaginary T y y := fun a => Boundary.const ⟪a,y⟫_ℂ
    obtain ⟨_,i⟩ := bridge r
    obtain ⟨_,j⟩ := bridge s
    obtain ⟨_,k⟩ := bridge (q u)
    obtain ⟨_,l⟩ := bridge (q v)
    have b := (i.double j θ φ).trans (k.double l θ φ).symm
    rw [hu,hv] at b
    exact b
  change ⟪x,U.U t x⟫_ℂ = ⟪x,x⟫_ℂ at e
  apply sub_eq_zero.mp
  rw [← norm_eq_zero,← sq_eq_zero_iff,norm_sub_rev,norm_sub_sq (𝕜:=ℂ),e,
    LinearIsometryEquiv.norm_map,inner_self_eq_norm_sq]
  ring

end
end Theory.ImaginaryTime
