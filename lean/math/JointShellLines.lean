import math.JointShellLaplacian

/-!
# Second derivatives along the four coordinate lines

Linearity of the second derivative needs differentiability of the first
derivative. The hypotheses are local, so they apply at every positive
time without imposing any condition at zero.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical


def Twice (f : ℝ → ℝ) : Prop :=
  (∀ᶠ s in 𝓝 (0:ℝ), DifferentiableAt ℝ f s) ∧ DifferentiableAt ℝ (deriv f) 0

variable {f g : ℝ → ℝ}

theorem twice_of_first {u : ℝ → ℝ} (a : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt f (u s) s)
    (b : DifferentiableAt ℝ u 0) : Twice f := by
  exact ⟨a.mono fun _ h => h.differentiableAt,
    b.congr_of_eventuallyEq (a.mono fun _ h => h.deriv)⟩

theorem Twice.add (a : Twice f) (b : Twice g) : Twice (fun s => f s + g s) := by
  refine twice_of_first (u:=fun s => deriv f s + deriv g s) ?_ (a.2.add b.2)
  filter_upwards [a.1,b.1] with s h k using h.hasDerivAt.add k.hasDerivAt

theorem Twice.scale (a : Twice f) (c : ℝ) : Twice (fun s => c*f s) := by
  refine twice_of_first (u:=fun s => c*deriv f s) ?_ (a.2.const_mul c)
  filter_upwards [a.1] with s h using h.hasDerivAt.const_mul c

theorem Twice.sum_second (a : Twice f) (b : Twice g) :
    deriv (deriv (fun s => f s + g s)) 0 = deriv (deriv f) 0 + deriv (deriv g) 0 := by
  have e : deriv (fun s => f s + g s) =ᶠ[𝓝 (0:ℝ)] fun s => deriv f s + deriv g s := by
    filter_upwards [a.1,b.1] with s h k using (h.hasDerivAt.add k.hasDerivAt).deriv
  exact e.deriv_eq.trans (a.2.hasDerivAt.add b.2.hasDerivAt).deriv

theorem Twice.scale_second (a : Twice f) (c : ℝ) :
    deriv (deriv (fun s => c*f s)) 0 = c*deriv (deriv f) 0 := by
  have e : deriv (fun s => c*f s) =ᶠ[𝓝 (0:ℝ)] fun s => c*deriv f s := by
    filter_upwards [a.1] with s h using (h.hasDerivAt.const_mul c).deriv
  exact e.deriv_eq.trans (a.2.hasDerivAt.const_mul c).deriv

def Regular (F : ℝ → Vec → ℝ) : Prop :=
  ∀ t > 0, ∀ x : Vec, Twice (fun s => F (t+s) x) ∧
    ∀ i, Twice (fun s : ℝ => F t (x+s • axis i))

variable {F G : ℝ → Vec → ℝ} {t : ℝ}

theorem Regular.add (a : Regular F) (b : Regular G) :
    Regular (fun t x => F t x + G t x) :=
  fun t p x => ⟨(a t p x).1.add (b t p x).1,fun i => ((a t p x).2 i).add ((b t p x).2 i)⟩

theorem Regular.scale (a : Regular F) (c : ℝ) : Regular (fun t x => c*F t x) :=
  fun t p x => ⟨(a t p x).1.scale c,fun i => ((a t p x).2 i).scale c⟩

theorem Regular.sum_lap (a : Regular F) (b : Regular G) (p : 0 < t) (x : Vec) :
    laplacian (fun t x => F t x + G t x) t x = laplacian F t x + laplacian G t x := by
  have e (i : Fin 3) := ((a t p x).2 i).sum_second ((b t p x).2 i)
  simp only [laplacian,(a t p x).1.sum_second (b t p x).1,e,Finset.sum_add_distrib]
  ring

theorem Regular.scale_lap (a : Regular F) (c : ℝ) (p : 0 < t) (x : Vec) :
    laplacian (fun t x => c*F t x) t x = c*laplacian F t x := by
  have e (i : Fin 3) := ((a t p x).2 i).scale_second c
  simp only [laplacian,(a t p x).1.scale_second c,e,← Finset.mul_sum,mul_add]

end
end Theory.JointShell
