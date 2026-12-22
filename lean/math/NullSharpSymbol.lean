import math.NullScalarCore

/-!
# Sharp field symbols and the coherent domain

These normalized exponential vectors are total. The vacuum-subtracted
two-point function on them is a product of classical fields, so the
canonical null stress of a coherent excitation is the square of its
classical null derivative.
-/
namespace Theory.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open scoped ContDiff FourierTransform SchwartzMap

theorem real_part_deriv {f : ℝ → ℂ} {v : ℂ} {u : ℝ} (h : HasDerivAt f v u) :
    HasDerivAt (fun t => (f t).re) v.re u := by
  change HasDerivAt (reCLM ∘ f) (reCLM v) u
  simpa using (reCLM.hasFDerivAt.comp_hasDerivAt u h)

namespace Core

def vectorSpace (C : Cut) : Submodule ℂ One where
  carrier := range (label C)
  zero_mem' := by
    obtain ⟨v,_⟩ := Mode.visible 0
    exact ⟨scale 0 (simple v 0),by simp [label,scale]⟩
  add_mem' := by
    rintro _ _ ⟨v,rfl⟩ ⟨w,rfl⟩
    exact ⟨plus v w,by simp [label,plus]⟩
  smul_mem' := by
    rintro c _ ⟨v,rfl⟩
    exact ⟨scale c v,by simp [label,scale]⟩

theorem dense (C : Cut) : DenseRange (label C) := by
  have h := CyclicIsometry.full (label_total C) (vectorSpace C).isClosed_topologicalClosure
    (fun v => (vectorSpace C).le_topologicalClosure ⟨v,rfl⟩)
  intro x
  change x ∈ (vectorSpace C).topologicalClosure
  rw [h]
  exact Submodule.mem_top

variable (v w : Core) (C : Cut)

def symbol (ℏ : ℝ) (p : Plane) (u : ℝ) :=
  conj ((v.line p).potential ℏ u) + (w.line p).potential ℏ u

def differentiated (ℏ : ℝ) (p : Plane) (u : ℝ) :=
  conj ((v.line p).current ℏ u) + (w.line p).current ℏ u

theorem linear_limit (ℏ : ℝ) (z : ℂ) (u a : ℝ) :
    Tendsto (fun n => linearSymbol (probe C ℏ z u a n) (label C v) (label C w)) atTop
      (𝓝 (v.symbol w ℏ (z.re,z.im) u)) := by
  simp only [linearSymbol,← inner_conj_symm (label C v)]
  exact (continuous_conj.continuousAt.tendsto.comp (sharp_field C v ℏ z u a)).add
    (sharp_field C w ℏ z u a)

def solution (ℏ : ℝ) (z : ℂ) (u : ℝ) := 2 * ((v.line (z.re,z.im)).potential ℏ u).re
def derivative (ℏ : ℝ) (z : ℂ) (u : ℝ) := 2 * ((v.line (z.re,z.im)).current ℏ u).re

end Core

end
end Theory.NullStress
