import FromAxioms.NullFiniteSums
import FromAxioms.NullGeodesicFocusing

/-!
# Charge identity on a dense linear subspace

The matrix element of the actual vacuum modular group has derivative
minus i times the signed charge on every finite superposition. For
a normalized superposition the only state hypothesis needed for the
entropy bound is finiteness of the earlier relative entropy.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal
open LightFront ScalarPlane
open scoped ClosedSubmodule

namespace LinearDomain

variable {C : Cut} {ℏ : ℝ}

theorem real_energy (x : Space C) (B : Region) (m t : ℝ)
    (h : DifferentiableAt ℝ (matrix C x x B m t) 0) :
    (I * deriv (matrix C x x B m t) 0).im = 0 := by
  let W := B.motion C m
  have e : W.about t 0 x = x := by
    simp [CutEntropy.Motion.factor,CutEntropy.scale,W.unit,W.origin]
  have j : IsLocalMax (fun s => (matrix C x x B m t s).re) 0 := by
    refine Eventually.of_forall fun s => ?_
    change (⟪x,W.about t s x⟫_ℂ).re ≤ (⟪x,W.about t 0 x⟫_ℂ).re
    rw [e,show (⟪x,x⟫_ℂ).re = ‖x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) x,sq]
    exact (re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq
      (by rw [LinearIsometryEquiv.norm_map]))
  simpa only [mul_im,I_re,I_im,zero_mul,one_mul,zero_add] using
    j.hasDerivAt_eq_zero (real_part_deriv h.hasDerivAt)

theorem charge_identity (h : 0 < ℏ) (m : ℝ) (z : ℂ) (A t : ℝ)
    {x : Space C} (a : x ∈ domain C) :
    ((right x ℏ m z A t - left x ℏ m z A t : ℝ) : ℂ) =
      I * deriv (fun s => ⟪x,((Disk.region z A).motion C m).about t s x⟫_ℂ) 0 := by
  obtain ⟨_,_,d,e⟩ := measured h m z A t a
  apply Complex.ext
  · exact e
  exact (real_energy x _ m t d).symm

variable {x : State C.space} {m : ℝ} {z : ℂ}

theorem regular_state (h : 0 < ℏ) (a : x.val ∈ domain C) : RegularState x ℏ m :=
  ⟨h,ae_of_all _ (measured h m 0 1 0 a).1⟩

theorem local_iff (h : 0 < ℏ) (a : x.val ∈ domain C) :
    Local x ℏ m z ↔
      ∀ᶠ A in 𝓝[>] (0:ℝ), ((Disk.region z A).split C m).Earlier x := by
  obtain ⟨s,b,_⟩ := measured h m z 1 0 a
  exact b.localCriterion (s z)

theorem upper_limsup (h : 0 < ℏ) (a : x.val ∈ domain C)
    (k : ∀ᶠ A in 𝓝[>] (0:ℝ), ((Disk.region z A).split C m).Earlier x) :
    limsup (fun A => limsup (fun t =>
      ((CutEntropy.curvature (entropy x ℏ m z A) t / A : ℝ) : EReal))
        (𝓝[>] (0:ℝ))) (𝓝[>] (0:ℝ)) ≤
      ((2*π*stress x.val ℏ 0 z/ℏ : ℝ) : EReal) :=
  NullStress.upper_limsup (regular_state h a) ((local_iff h a).mpr k)

end LinearDomain

end
end FromAxioms.NullStress
