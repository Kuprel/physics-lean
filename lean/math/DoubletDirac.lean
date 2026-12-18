import math.DoubletCurvature
import math.SpinFrameMaximum

/-!
# The twisted Dirac equation on the round spin frames

Vertical rotations act on a section by the inverse spin action on the
left and the two-component rotation on the right. The horizontal
commutator then computes the curvature without a background index input.
-/
namespace Theory.Doublet
open Matrix FrameCalculus
open QEDLoop (γ contracted)
open scoped Matrix.Norms.L2Operator
noncomputable section

def D (f : M → V) (g : M) := ∑ i, γ i * X (horizontal i) f g

structure ZeroMode (f : M → V) : Prop where
  smooth : ContDiff ℝ 2 f
  equivariant : ∀ g ∈ orbit, ∀ i j, i < j →
    X (vertical i j) f g = -(vertical i j * f g) + f g * gauge i j
  kernel : ∀ g ∈ orbit, D f g = 0

variable {f : M → V} {g : M}

theorem ZeroMode.commutator (h : ZeroMode f) (hg : g ∈ orbit) {i j : I₄} (hij : i < j) :
    X (horizontal i) (X (horizontal j) f) g - X (horizontal j) (X (horizontal i) f) g =
      curvature (f g) i j := by
  rw [bracket h.smooth,frame_bracket hij,curvature]
  have hn (a : M) : X (-a) f g = -X a f g := by simp [X]
  rw [hn,h.equivariant g hg _ _ hij]
  abel

theorem ZeroMode.differentiated (h : ZeroMode f) (hg : g ∈ orbit) (i : I₄) :
    ∑ j, γ j * X (horizontal i) (X (horizontal j) f) g = 0 := by
  have hterm (j : I₄) :
      HasDerivAt (fun s => γ j * X (horizontal j) f (path g (horizontal i) s))
        (γ j * X (horizontal i) (X (horizontal j) f) g) 0 := by
    let L : V →L[ℝ] V := (mulLeftLinearMap (Fin 2) ℝ (γ j)).toContinuousLinearMap
    have he := differentiate
      ((FrameCalculus.smooth h.smooth (horizontal j)).differentiable one_ne_zero) g (horizontal i) 0
    rw [start] at he
    exact L.hasFDerivAt.comp_hasDerivAt 0 he
  have hd : HasDerivAt (fun s => D f (path g (horizontal i) s))
      (∑ j, γ j * X (horizontal i) (X (horizontal j) f) g) 0 :=
    HasDerivAt.fun_sum (fun j _ => hterm j)
  have he : (fun s => D f (path g (horizontal i) s)) = fun _ => 0 :=
    funext fun s => h.kernel _ (path_mem hg i s)
  rw [he] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem ZeroMode.square (h : ZeroMode f) (hg : g ∈ orbit) :
    ∑ i, X (horizontal i) (X (horizontal i) f) g = potential (f g) := by
  have e := QEDLoop.square_at
    (fun i j => X (horizontal i) (X (horizontal j) f) g) (curvature (f g))
    (fun _ _ hij => h.commutator hg hij)
  simp only [contracted,← Matrix.mul_sum,h.differentiated hg, Matrix.mul_zero,
    Finset.sum_const_zero] at e
  rw [← contraction]
  exact eq_neg_of_add_eq_zero_left e.symm

theorem seed_zero : ZeroMode (fun _ => seed) := by
  constructor
  · exact contDiff_const
  · intro g _ i j h
    have he := invariant h
    rw [curvature,sub_eq_zero] at he
    simp [X,he]
  · intro g _
    simp [D,X]

end
end Theory.Doublet
