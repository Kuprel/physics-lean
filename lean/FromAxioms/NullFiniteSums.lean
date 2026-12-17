import FromAxioms.NullWeylVariation

/-!
# The linear span of coherent states

The variation of each matrix element extends by addition and complex
scaling separately in each argument. This gives the algebraic span
with no orthogonality assumption on the coherent vectors.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal
open LightFront ScalarPlane
open scoped ClosedSubmodule

namespace LinearDomain

variable {C : Cut} {ℏ m : ℝ} {z : ℂ} {A t : ℝ} {x y w : Space C}

theorem weighted_eq (x y : Space C) (c : ℂ) :
    weighted x y c = fun a b r s =>
      (c * (product (field C a) (field C b) r s x y /
        product (field C a) (field C b) r s (C.coherent 0) (C.coherent 0))).re := rfl

theorem Pair.zero_left (ℏ m : ℝ) (z : ℂ) (A t : ℝ) (y : Space C) :
    Pair ℏ m z A t 0 y := by
  intro c
  simpa only [weighted_eq,product,matrix,inner_zero_left,zero_div,mul_zero,zero_re]
    using Variation.zero C ℏ z A t

theorem Pair.zero_right (ℏ m : ℝ) (z : ℂ) (A t : ℝ) (x : Space C) :
    Pair ℏ m z A t x 0 := by
  intro c
  simpa only [weighted_eq,product,matrix,map_zero,inner_zero_right,zero_div,mul_zero,zero_re]
    using Variation.zero C ℏ z A t

theorem Pair.add_left (h : Pair ℏ m z A t x w) (k : Pair ℏ m z A t y w) :
    Pair ℏ m z A t (x+y) w := by
  intro c
  simpa only [weighted_eq,product,matrix,inner_add_left,add_div,mul_add,add_re]
    using (h c).add (k c)

theorem Pair.add_right (h : Pair ℏ m z A t w x) (k : Pair ℏ m z A t w y) :
    Pair ℏ m z A t w (x+y) := by
  intro c
  simpa only [weighted_eq,product,matrix,map_add,inner_add_right,add_div,mul_add,add_re]
    using (h c).add (k c)

theorem Pair.smul_left (h : Pair ℏ m z A t x y) (r : ℂ) :
    Pair ℏ m z A t (r • x) y := by
  intro c
  simpa only [weighted_eq,product,matrix,inner_smul_left,mul_div_assoc,mul_assoc]
    using h (c * conj r)

theorem Pair.smul_right (h : Pair ℏ m z A t x y) (r : ℂ) :
    Pair ℏ m z A t x (r • y) := by
  intro c
  simpa only [weighted_eq,product,matrix,map_smul,inner_smul_right,mul_div_assoc,mul_assoc]
    using h (c * r)

def domain (C : Cut) : Submodule ℂ (Space C) :=
  Submodule.span ℂ (range (Core.state C))

theorem dense (C : Cut) : Dense (domain C : Set (Space C)) := by
  have h := CyclicIsometry.full (Core.coherent_total C) (domain C).isClosed_topologicalClosure
    (fun v => (domain C).le_topologicalClosure (Submodule.subset_span (mem_range_self v)))
  intro x
  change x ∈ (domain C).topologicalClosure
  rw [h]
  exact Submodule.mem_top

theorem pair (h : 0 < ℏ) (m : ℝ) (z : ℂ) (A t : ℝ)
    (a : x ∈ domain C) (b : y ∈ domain C) : Pair ℏ m z A t x y := by
  unfold domain at a b
  induction a using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,rfl⟩ := hx
    induction b using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w,rfl⟩ := hy
      exact pair_coherent h m z A t C v w
    | zero => exact Pair.zero_right _ _ _ _ _ _
    | add _ _ _ _ i j => exact i.add_right j
    | smul c _ _ i => exact i.smul_right c
  | zero => exact Pair.zero_left _ _ _ _ _ _
  | add _ _ _ _ i j => exact i.add_left j
  | smul c _ _ i => exact i.smul_left c

theorem measured (h : 0 < ℏ) (m : ℝ) (z : ℂ) (A t : ℝ) (a : x ∈ domain C) :
    (∀ y, SmoothAt x ℏ y) ∧ Bounds (stress x ℏ) ∧
    DifferentiableAt ℝ (matrix C x x (Disk.region z A) m t) 0 ∧
    right x ℏ m z A t - left x ℏ m z A t =
      (I * deriv (matrix C x x (Disk.region z A) m t) 0).re := by
  have r := pair h m z A t a a 1
  simp only [weighted_eq,one_mul] at r
  obtain ⟨K,d,i,j,l,p⟩ := r
  have w : ∀ e f, Twice x (field C e) (field C f) :=
    fun e f => ⟨i e f,(j e f).differentiableAt⟩
  have e : K = kernel x := by
    funext u v
    change K u v = -deriv (fun s => deriv (characteristic x (field C u) (field C v) s) 0) 0
    have q : deriv (fun s => deriv (characteristic x (field C u) (field C v) s) 0) 0 =
        -K u v := (j u v).deriv
    rw [q,neg_neg]
  rw [e] at p
  obtain ⟨u,v,k⟩ := p.read w m
  exact ⟨u,v,l.differentiableAt,by rw [l.deriv,k]⟩

end LinearDomain

end
end FromAxioms.NullStress
