import math.JointShellLines

/-!
# Two derivatives of scalar functions on a line

The rules below keep both derivatives at the base point, along with
the neighborhood differentiability needed for the product and chain
rules on second derivatives.
-/
namespace Theory.WardRadial
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real JointShell
open scoped InnerProductSpace Classical

variable {a b f g : ℝ → ℝ} {p q r s t u v w : ℝ}

structure Jet (f : ℝ → ℝ) (p q t : ℝ) : Prop where
  near : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ f x
  first : HasDerivAt f p t
  second : HasDerivAt (deriv f) q t

theorem Jet.rewrite (h : Jet f p q t) (e : g = f) (j : q = r) : Jet g p r t :=
  e.symm ▸ j ▸ h

theorem Jet.regular (h : Jet f p q 0) : Twice f := ⟨h.near,h.second.differentiableAt⟩

theorem Jet.add (h : Jet f p q t) (j : Jet g r s t) :
    Jet (fun x => f x + g x) (p+r) (q+s) t := by
  refine ⟨?_,h.first.add j.first,(h.second.add j.second).congr_of_eventuallyEq ?_⟩
  · filter_upwards [h.near,j.near] with x m n using m.add n
  filter_upwards [h.near,j.near] with x m n using (m.hasDerivAt.add n.hasDerivAt).deriv

theorem Jet.scale (h : Jet f p q t) (c : ℝ) :
    Jet (fun x => c*f x) (c*p) (c*q) t := by
  refine ⟨?_,h.first.const_mul c,(h.second.const_mul c).congr_of_eventuallyEq ?_⟩
  · filter_upwards [h.near] with x m using m.const_mul c
  filter_upwards [h.near] with x m using (m.hasDerivAt.const_mul c).deriv

theorem Jet.mul (h : Jet f p q t) (j : Jet g r s t) :
    Jet (fun x => f x * g x) (p*g t+f t*r) (q*g t+2*p*r+f t*s) t := by
  refine ⟨?_,h.first.mul j.first,?_⟩
  · filter_upwards [h.near,j.near] with x m n using m.mul n
  have a := (h.second.mul j.first).add (h.first.mul j.second)
  refine (a.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [h.first.deriv,j.first.deriv]
    ring
  filter_upwards [h.near,j.near] with x m n using (m.hasDerivAt.mul n.hasDerivAt).deriv

theorem Jet.comp (h : Jet f p q (g t)) (j : Jet g r s t) :
    Jet (fun x => f (g x)) (p*r) (q*r^2+p*s) t := by
  have y := j.first.continuousAt.eventually h.near
  refine ⟨?_,h.first.comp t j.first,?_⟩
  · filter_upwards [y,j.near] with x m n using m.comp x n
  have a := (h.second.comp t j.first).mul j.second
  refine (a.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Function.comp_apply,h.first.deriv,j.first.deriv]
    ring
  filter_upwards [y,j.near] with x m n using (m.hasDerivAt.comp x n.hasDerivAt).deriv

theorem affine (t : ℝ) : Jet (fun x => x) 1 0 t :=
  ⟨Eventually.of_forall fun _ => differentiableAt_id,hasDerivAt_id' _,
    by simpa only [deriv_id''] using hasDerivAt_const t (1:ℝ)⟩

theorem constant (t u : ℝ) : Jet (fun _ => u) 0 0 t :=
  ⟨Eventually.of_forall fun _ => differentiableAt_const _,hasDerivAt_const _ _,
    by simp only [deriv_const']; exact hasDerivAt_const _ _⟩

def line (u c x : ℝ) := u + 2*c*x + x^2

theorem line_zero (u c : ℝ) : line u c 0 = u := by simp [line]

theorem on_line (u c : ℝ) : Jet (line u c) (2*c) 2 0 := by
  have a := affine 0
  have h := ((constant 0 u).add (a.scale (2*c))).add (a.mul a)
  unfold line
  simpa [sq] using h

end
end Theory.WardRadial
