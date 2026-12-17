import FromAxioms.NullScalarCore

/-!
# Sharp field symbols and the coherent domain

These normalized exponential vectors are total. The vacuum-subtracted
two-point function on them is a product of classical fields, so the
canonical null stress of a coherent excitation is the square of its
classical null derivative.
-/
namespace FromAxioms.NullStress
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

def state (C : Cut) (v : Core) := C.coherent (label C v)

theorem coherent_total (C : Cut) : CyclicIsometry.Total (state C) := by
  intro x h
  apply C.coherent_total
  intro y
  exact (dense C).induction_on y
    (p:=fun z => ⟪C.coherent z,x⟫_ℂ = 0)
    (isClosed_eq (C.coherent_cont.inner continuous_const) continuous_const) h

variable (v w : Core) (C : Cut)

def symbol (ℏ : ℝ) (p : Plane) (u : ℝ) :=
  conj ((v.line p).potential ℏ u) + (w.line p).potential ℏ u

def differentiated (ℏ : ℝ) (p : Plane) (u : ℝ) :=
  conj ((v.line p).current ℏ u) + (w.line p).current ℏ u

theorem field_deriv (ℏ : ℝ) (p : Plane) (u : ℝ) :
    HasDerivAt (v.symbol w ℏ p) (v.differentiated w ℏ p u) u :=
  ((v.line p).potential_deriv ℏ u).star.add ((w.line p).potential_deriv ℏ u)

theorem linear_limit (ℏ : ℝ) (z : ℂ) (u a : ℝ) :
    Tendsto (fun n => linearSymbol (probe C ℏ z u a n) (label C v) (label C w)) atTop
      (𝓝 (v.symbol w ℏ (z.re,z.im) u)) := by
  simp only [linearSymbol,← inner_conj_symm (label C v)]
  exact (continuous_conj.continuousAt.tendsto.comp (sharp_field C v ℏ z u a)).add
    (sharp_field C w ℏ z u a)

theorem sharp_matrix (ℏ : ℝ) (z : ℂ) (u b a : ℝ) :
    Tendsto (fun n => matrixNormal C (probe C ℏ z u 0 n) (probe C ℏ z b a n)
      (label C v) (label C w)) atTop
      (𝓝 (⟪state C v,state C w⟫_ℂ * v.symbol w ℏ (z.re,z.im) u *
        v.symbol w ℏ (z.re,z.im) b).re) := by
  simp only [matrix_symbol]
  exact continuous_re.continuousAt.tendsto.comp
    (((linear_limit v w C ℏ z u 0).const_mul _).mul (linear_limit v w C ℏ z b a))

def solution (ℏ : ℝ) (z : ℂ) (u : ℝ) := 2 * ((v.line (z.re,z.im)).potential ℏ u).re
def derivative (ℏ : ℝ) (z : ℂ) (u : ℝ) := 2 * ((v.line (z.re,z.im)).current ℏ u).re

theorem solution_deriv (ℏ : ℝ) (z : ℂ) (u : ℝ) :
    HasDerivAt (v.solution ℏ z) (v.derivative ℏ z u) u :=
  (real_part_deriv ((v.line _).potential_deriv ℏ u)).const_mul 2

theorem sharp_covariance (ℏ : ℝ) (z : ℂ) (u b a : ℝ) :
    Tendsto (regulated (state C v) ℏ z u b a) atTop
      (𝓝 (v.solution ℏ z u * v.solution ℏ z b)) := by
  unfold regulated
  simp only [state,normal_coherent]
  exact (((continuous_re.continuousAt.tendsto.comp
    (sharp_field C v ℏ z u 0)).const_mul 2)).mul
      ((continuous_re.continuousAt.tendsto.comp (sharp_field C v ℏ z b a)).const_mul 2)

theorem covariance_eq (ℏ : ℝ) (z : ℂ) (u b : ℝ) :
    covariance (state C v) ℏ z u b = v.solution ℏ z u * v.solution ℏ z b :=
  (v.sharp_covariance C ℏ z u b 0).limUnder_eq

theorem first_eq (ℏ : ℝ) (z : ℂ) (u b : ℝ) :
    first (state C v) ℏ z u b = v.derivative ℏ z u * v.solution ℏ z b := by
  simp only [first,covariance_eq]
  exact ((v.solution_deriv ℏ z u).mul_const _).deriv

theorem canonical (ℏ : ℝ) (z : ℂ) (u : ℝ) :
    stress (state C v) ℏ u z = (v.derivative ℏ z u)^2 := by
  simp only [stress,funext (v.first_eq C ℏ z u),sq]
  exact ((v.solution_deriv ℏ z u).const_mul _).deriv

theorem smooth (ℏ : ℝ) (z : ℂ) : SmoothAt (state C v) ℏ z := by
  constructor
  · exact fun _ _ _ _ => twice_coherent _ _ _ _
  · intro u b a
    rw [covariance_eq]
    exact v.sharp_covariance C ℏ z u b a
  · intro u b
    simp only [covariance_eq]
    exact ((v.solution_deriv ℏ z u).mul_const _).differentiableAt
  intro u
  rw [funext (v.first_eq C ℏ z u)]
  exact ((v.solution_deriv ℏ z u).const_mul _).differentiableAt

end Core

end
end FromAxioms.NullStress
