import math.ImaginaryTime
import math.StripMatrix
import math.StripTwice

/-!
# Determining real times from imaginary time

The midpoint is a vector by the three-lines bound. Two averages of
a real-time coefficient evaluate to a pairing of two such vectors.
Reflection identifies this pairing using only the endpoint data.
-/
namespace Theory.ImaginaryTime
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Real Topology FourierTransform

open ModularStrip Stone StripIntegral
open scoped ComplexConjugate InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : Flow H} {x y z u v w : H}

/-- A common vector for all the weak midpoint values. -/
def Bridge (U : Flow H) (x y z : H) : Prop :=
  ∀ a : H, ∃ F : ℂ → ℂ, Regular F ∧
    (∀ t, F (edge t) = ⟪a,U.U t x⟫_ℂ) ∧
    (∀ t, F (1 + edge t) = ⟪a,U.U t y⟫_ℂ) ∧
    ∀ t, F (1/2 + edge t) = ⟪a,U.U t z⟫_ℂ

theorem bridge [CompleteSpace H] (h : Imaginary U x y) : ∃ z, Bridge U x y z := by
  choose F r l k using h
  obtain ⟨z,m⟩ := midpoint F r l k
  exact ⟨z,fun a => ⟨F a,r a,l a,k a,m a⟩⟩

theorem Bridge.pairing (h : Bridge U x y z) (k : Bridge U u v w) :
    ⟪w,z⟫_ℂ = ⟪u,y⟫_ℂ := by
  obtain ⟨F,r,_,d,m⟩ := h u
  obtain ⟨G,s,e,_,n⟩ := k z
  have a := (StripTransforms.upper r).unique (StripTransforms.reflect
    (StripTransforms.lower s)) (fun t => by
      rw [show edge t / 2 = edge (t/2) by simp [edge]; ring,
        show conj (edge t) / 2 = edge (-(t/2)) by simp [edge]; ring,m,e,
        inner_conj_symm,move]) (right_mem 0)
  have b : F 1 = ⟪u,y⟫_ℂ := by simpa [edge,U.zero] using d 0
  have c : G (1/2) = ⟪z,w⟫_ℂ := by simpa [edge,U.zero] using n 0
  norm_num [edge,show (1/2 : ℂ)+1/2=1 by ring,b,c,inner_conj_symm] at a
  exact a.symm

def combine (θ : ℝ) (x y : H) : H :=
  (scale θ : ℂ) • y + (scale θ : ℂ)⁻¹ • x

theorem reflect_sample (f : ℝ → ℂ) (θ : ℝ) :
    sample θ (fun t => conj (f (-t))) = conj (sample θ f) := by
  unfold sample
  rw [← integral_conj,← integral_neg_eq_self (fun t => conj (kernel θ t * f t)) volume]
  apply integral_congr_ae
  filter_upwards with t
  simp [kernel,StripIntegral.w,axis,← exp_conj,← cosh_conj]

end
end Theory.ImaginaryTime
