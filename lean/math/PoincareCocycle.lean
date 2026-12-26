import Mathlib
import math.Irreducible

/-!
# Central terms in the Poincaré Lie algebra in 3+1 dimensions

Use real generators (divide the physicists' Hermitian generators by i).
R and B are rotations and boosts, T is time translation, and X,Y,Z are
spatial translations. With these boost signs [Bx,T] = −X and [Bx,X] = −T.
A central extension is specified on the ten generators by a skew scalar
array subject to Jacobi. The proof gives the ten changes of origin and
checks all components by linear combinations of the original identities.
-/
namespace Theory.PoincareCocycle

noncomputable section

inductive Gen where
  | Rx | Ry | Rz | Bx | By | Bz | T | X | Y | Z
  deriving DecidableEq

open Gen

/-- Apply v to the bracket of two basis elements. -/
def bracket {M : Type*} [AddCommGroup M] (v : Gen → M) : Gen → Gen → M
  | Rx, Ry => v Rz
  | Rx, Rz => -v Ry
  | Rx, By => v Bz
  | Rx, Bz => -v By
  | Rx, Y => v Z
  | Rx, Z => -v Y
  | Ry, Rx => -v Rz
  | Ry, Rz => v Rx
  | Ry, Bx => -v Bz
  | Ry, Bz => v Bx
  | Ry, X => -v Z
  | Ry, Z => v X
  | Rz, Rx => v Ry
  | Rz, Ry => -v Rx
  | Rz, Bx => v By
  | Rz, By => -v Bx
  | Rz, X => v Y
  | Rz, Y => -v X
  | Bx, Ry => v Bz
  | Bx, Rz => -v By
  | Bx, By => -v Rz
  | Bx, Bz => v Ry
  | Bx, T => -v X
  | Bx, X => -v T
  | By, Rx => -v Bz
  | By, Rz => v Bx
  | By, Bx => v Rz
  | By, Bz => -v Rx
  | By, T => -v Y
  | By, Y => -v T
  | Bz, Rx => v By
  | Bz, Ry => -v Bx
  | Bz, Bx => -v Ry
  | Bz, By => v Rx
  | Bz, T => -v Z
  | Bz, Z => -v T
  | T, Bx => v X
  | T, By => v Y
  | T, Bz => v Z
  | X, Ry => v Z
  | X, Rz => -v Y
  | X, Bx => v T
  | Y, Rx => -v Z
  | Y, Rz => v X
  | Y, By => v T
  | Z, Rx => v Y
  | Z, Ry => -v X
  | Z, Bz => v T
  | _, _ => 0

def cyclic (ω : Gen → Gen → ℝ) (a b c : Gen) :=
  bracket (fun i => ω i c) a b + bracket (fun i => ω i a) b c +
  bracket (fun i => ω i b) c a

/-- Each generator itself occurs as a bracket. -/
def shift (ω : Gen → Gen → ℝ) : Gen → ℝ
  | Rx => ω Ry Rz
  | Ry => ω Rz Rx
  | Rz => ω Rx Ry
  | Bx => ω Ry Bz
  | By => ω Rz Bx
  | Bz => ω Rx By
  | T => ω X Bx
  | X => ω Ry Z
  | Y => ω Rz X
  | Z => ω Rx Y

local macro "normalize_terms" : tactic =>
  `(tactic| (dsimp only [cyclic, bracket, shift]; ring))

/-- The second Lie algebra cohomology with real trivial coefficients
vanishes. The splitting is unique since the algebra is perfect. -/
theorem exact_cocycle (ω : Gen → Gen → ℝ) (sk : ∀ a b, ω a b + ω b a = 0)
    (jac : ∀ a b c, cyclic ω a b c = 0) :
    ∀ a b, ω a b = bracket (shift ω) a b := by
  intro a b
  cases a <;> cases b
  · linear_combination (norm := normalize_terms) (1/2) * sk Rx Rx
  · rfl
  · linear_combination (norm := normalize_terms) sk Rx Rz
  · linear_combination (norm := normalize_terms) sk Rx Bx + (1/2) * sk Ry By + (1/2) * sk Rz Bz - (1/2) * jac Rx Ry Bz + (1/2) * jac Rx Rz By
  · rfl
  · linear_combination (norm := normalize_terms) sk Rx Bz + jac Rx Ry Bx
  · linear_combination (norm := normalize_terms) jac Ry Rz T
  · linear_combination (norm := normalize_terms) -jac By Bz X
  · rfl
  · linear_combination (norm := normalize_terms) sk Rx Z + jac Rx Ry X
  · linear_combination (norm := normalize_terms) sk Rx Ry
  · linear_combination (norm := normalize_terms) (1/2) * sk Ry Ry
  · rfl
  · linear_combination (norm := normalize_terms) sk Rx By - jac Rx Rz Bx
  · linear_combination (norm := normalize_terms) (1/2) * sk Rx Bx + sk Ry By + (1/2) * sk Rz Bz - (1/2) * jac Rx Ry Bz - (1/2) * jac Ry Rz Bx
  · rfl
  · linear_combination (norm := normalize_terms) -jac Rx Rz T
  · linear_combination (norm := normalize_terms) sk Rx Y - jac Rx Rz X
  · linear_combination (norm := normalize_terms) jac Bx Bz Y
  · rfl
  · rfl
  · linear_combination (norm := normalize_terms) sk Ry Rz
  · linear_combination (norm := normalize_terms) (1/2) * sk Rz Rz
  · rfl
  · linear_combination (norm := normalize_terms) sk Ry Bz + jac Rx Ry By
  · linear_combination (norm := normalize_terms) (1/2) * sk Rx Bx + (1/2) * sk Ry By + sk Rz Bz + (1/2) * jac Rx Rz By - (1/2) * jac Ry Rz Bx
  · linear_combination (norm := normalize_terms) jac Rx Ry T
  · rfl
  · linear_combination (norm := normalize_terms) sk Ry Z + jac Rx Ry Y
  · linear_combination (norm := normalize_terms) -jac Bx By Z
  · linear_combination (norm := normalize_terms) -(1/2) * sk Ry By - (1/2) * sk Rz Bz + (1/2) * jac Rx Ry Bz - (1/2) * jac Rx Rz By
  · linear_combination (norm := normalize_terms) -sk Rx By + sk Ry Bx + jac Rx Rz Bx
  · linear_combination (norm := normalize_terms) sk Rz Bx
  · linear_combination (norm := normalize_terms) (1/2) * sk Bx Bx
  · linear_combination (norm := normalize_terms) sk Rx Ry + sk Bx By - jac Rx Bx Bz
  · linear_combination (norm := normalize_terms) sk Bx Bz + jac Rx Bx By
  · linear_combination (norm := normalize_terms) sk Ry Z + jac Ry Bz T
  · linear_combination (norm := normalize_terms) sk Bx X
  · linear_combination (norm := normalize_terms) jac Ry Bz Y
  · linear_combination (norm := normalize_terms) -jac Rz By Z
  · linear_combination (norm := normalize_terms) sk Rx By
  · linear_combination (norm := normalize_terms) -(1/2) * sk Rx Bx - (1/2) * sk Rz Bz + (1/2) * jac Rx Ry Bz + (1/2) * jac Ry Rz Bx
  · linear_combination (norm := normalize_terms) -sk Ry Bz + sk Rz By - jac Rx Ry By
  · linear_combination (norm := normalize_terms) -sk Rx Ry + jac Rx Bx Bz
  · linear_combination (norm := normalize_terms) (1/2) * sk By By
  · linear_combination (norm := normalize_terms) sk Ry Rz + sk By Bz + jac Ry Bx By
  · linear_combination (norm := normalize_terms) jac Rx Ry X - jac Rx Bz T
  · linear_combination (norm := normalize_terms) -jac Rx Bz X
  · linear_combination (norm := normalize_terms) sk By Y - jac Rx By Z - jac Ry Bx Z
  · linear_combination (norm := normalize_terms) jac Rz Bx Z
  · linear_combination (norm := normalize_terms) -jac Rx Ry Bx
  · linear_combination (norm := normalize_terms) sk Ry Bz
  · linear_combination (norm := normalize_terms) -(1/2) * sk Rx Bx - (1/2) * sk Ry By - (1/2) * jac Rx Rz By + (1/2) * jac Ry Rz Bx
  · linear_combination (norm := normalize_terms) -jac Rx Bx By
  · linear_combination (norm := normalize_terms) -sk Ry Rz - jac Ry Bx By
  · linear_combination (norm := normalize_terms) (1/2) * sk Bz Bz
  · linear_combination (norm := normalize_terms) sk Rx Y + jac Rx By T
  · linear_combination (norm := normalize_terms) jac Rx By X
  · linear_combination (norm := normalize_terms) -jac Ry Bx Y
  · linear_combination (norm := normalize_terms) -jac Ry Bx Z
  · linear_combination (norm := normalize_terms) -jac Rx Bx X
  · linear_combination (norm := normalize_terms) -jac Ry By Y
  · linear_combination (norm := normalize_terms) -jac Rz Bz Z
  · linear_combination (norm := normalize_terms) -sk Ry Z + sk Bx T - jac Ry Bz T
  · linear_combination (norm := normalize_terms) sk By T - jac Rx Ry X + jac Rx Bz T
  · linear_combination (norm := normalize_terms) -sk Rx Y + sk Bz T - jac Rx By T
  · linear_combination (norm := normalize_terms) (1/2) * sk T T
  · linear_combination (norm := normalize_terms) jac By X Y
  · linear_combination (norm := normalize_terms) -jac Bx X Y
  · linear_combination (norm := normalize_terms) -jac Bx X Z
  · linear_combination (norm := normalize_terms) -jac Rx Bx T
  · linear_combination (norm := normalize_terms) -sk Rx Y + sk Ry X + jac Rx Rz X
  · linear_combination (norm := normalize_terms) sk Rz X
  · rfl
  · linear_combination (norm := normalize_terms) -jac Ry By Z
  · linear_combination (norm := normalize_terms) jac Rz Bz Y
  · linear_combination (norm := normalize_terms) -jac Ry T Z
  · linear_combination (norm := normalize_terms) (1/2) * sk X X
  · linear_combination (norm := normalize_terms) -jac Ry Y Z
  · linear_combination (norm := normalize_terms) -jac Rz Y Z
  · linear_combination (norm := normalize_terms) sk Rx Y
  · linear_combination (norm := normalize_terms) -jac Ry By T
  · linear_combination (norm := normalize_terms) -sk Ry Z + sk Rz Y - jac Rx Ry Y
  · linear_combination (norm := normalize_terms) jac Rx Bx Z
  · linear_combination (norm := normalize_terms) jac Rx By Z + jac Ry Bx Z
  · linear_combination (norm := normalize_terms) -jac Rz Bz X
  · linear_combination (norm := normalize_terms) jac Rx T Z
  · linear_combination (norm := normalize_terms) jac Rx X Z
  · linear_combination (norm := normalize_terms) (1/2) * sk Y Y
  · linear_combination (norm := normalize_terms) jac Rz X Z
  · linear_combination (norm := normalize_terms) -jac Rx Ry X
  · linear_combination (norm := normalize_terms) sk Ry Z
  · linear_combination (norm := normalize_terms) -jac Rz Bz T
  · linear_combination (norm := normalize_terms) -jac Rx Bx Y
  · linear_combination (norm := normalize_terms) jac Ry By X
  · linear_combination (norm := normalize_terms) sk Bz Z + jac Ry Bx Z
  · linear_combination (norm := normalize_terms) -jac Rx T Y
  · linear_combination (norm := normalize_terms) -jac Rx X Y
  · linear_combination (norm := normalize_terms) -jac Ry X Y
  · linear_combination (norm := normalize_terms) (1/2) * sk Z Z

theorem unique (ω : Gen → Gen → ℝ) (sk : ∀ a b, ω a b + ω b a = 0)
    (jac : ∀ a b c, cyclic ω a b c = 0) :
    ∃! v, ∀ a b, ω a b = bracket v a b := by
  refine ⟨shift ω, exact_cocycle ω sk jac, ?_⟩
  intro v hv
  funext i
  cases i
  · exact (hv Ry Rz).symm
  · exact (hv Rz Rx).symm
  · exact (hv Rx Ry).symm
  · exact (hv Ry Bz).symm
  · exact (hv Rz Bx).symm
  · exact (hv Rx By).symm
  · exact (hv X Bx).symm
  · exact (hv Ry Z).symm
  · exact (hv Rz X).symm
  · exact (hv Rx Y).symm

/-- In any realization of the central extension, shifting the generators
by the computed multiples of the central element restores every bracket. -/
theorem corrected {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (g : Gen → L) (z : L) (central : ∀ x : L, ⁅z,x⁆ = 0)
    (ω : Gen → Gen → ℝ) (sk : ∀ a b, ω a b + ω b a = 0)
    (jac : ∀ a b c, cyclic ω a b c = 0)
    (h : ∀ a b, ⁅g a, g b⁆ = bracket g a b + ω a b • z) :
    let g' := fun i => g i + shift ω i • z
    ∀ a b, ⁅g' a, g' b⁆ = bracket g' a b := by
  intro g' a b
  have hcz (x : L) : ⁅x,z⁆ = 0 := by rw [← lie_skew, central, neg_zero]
  dsimp only [g']
  rw [add_lie, smul_lie, central, smul_zero, add_zero, lie_add, lie_smul, hcz,
    smul_zero, add_zero, h a b, exact_cocycle ω sk jac]
  cases a <;> cases b <;> simp [bracket, neg_smul, add_comm]

end
end Theory.PoincareCocycle
