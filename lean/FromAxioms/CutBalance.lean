import FromAxioms.ScalarMoments

/-!
# The entropy sum rule from complementary cocycles

The vacuum boost around t is the boost about zero conjugated by
translation through t. Positive translation moves the right algebra
inside itself. With Z(t) = exp(i t P), the boost M(s) conjugates Z(t)
to Z(exp(-2πs) t). Complementary vacuum-to-state cocycles at s and -s
multiply on the state vector to this vacuum boost. Their individual
scalar moments are minus the right and plus the left relative entropy.

The scalar product rule gives the change of their difference between
two cuts. This is the finite first moment case of the entropy sum
rule in Faulkner, arXiv:2611.11920, Proposition 2.
-/
namespace FromAxioms.CutEntropy
open Filter Topology Real
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def scale (s : ℝ) := exp (2*π*s)

structure Motion (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  Z : ℝ → UnitaryOp H
  M : ℝ → UnitaryOp H
  origin : ∀ x, Z 0 x = x
  group : ∀ t u x, Z t (Z u x) = Z (t+u) x
  unit : ∀ x, M 0 x = x
  affine : ∀ t s x, Z t (M s x) = M s (Z (scale s*t) x)

namespace Motion
variable (A : Motion H) {x : H} {E t : ℝ}

def about (t s : ℝ) := ((A.Z (-t)).trans (A.M s)).trans (A.Z t)

theorem factor (t s : ℝ) (x : H) :
    A.about t s x = A.M s (A.Z ((scale s-1)*t) x) := by
  rw [about,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,
    A.affine,A.group,sub_mul,one_mul,sub_eq_add_neg]

theorem at_zero (x : H) (s : ℝ) : A.about 0 s x = A.M s x := by
  rw [A.factor,mul_zero,A.origin]

theorem scale_energy (h : Energy A.Z x E) (s : ℝ) :
    Energy A.Z (A.M s x) (E*scale s) := by
  have e := h.time (f:=fun t => scale s*t) (mul_zero _) (hasDerivAt_const_mul _)
  constructor
  · simpa only [amp,A.affine,LinearIsometryEquiv.inner_map_map] using! e.re
  · simpa only [amp,A.affine,LinearIsometryEquiv.inner_map_map] using! e.im

structure Cocycles (x : H) (t R L : ℝ) where
  U : ℝ → UnitaryOp H
  V : ℝ → UnitaryOp H
  right : Energy U x (-R)
  left : Energy V x L
  startU : U 0 x = x
  startV : V 0 x = x
  product : ∀ s, A.about t s x = U s (V s x)

variable {A} {r l r₀ l₀ : ℝ}

theorem Cocycles.moment (C : A.Cocycles x t r l) : Energy (A.about t) x (l-r) := by
  rw [sub_eq_neg_add]
  exact C.right.product C.left C.startU C.startV C.product

theorem balance (h : Energy A.Z x E)
    (B : A.Cocycles x 0 r₀ l₀) (C : A.Cocycles x t r l) :
    l-r = l₀-r₀ + E*(2*π*t) := by
  have b : Energy A.M x (l₀-r₀) := by
    have e := B.moment
    constructor
    · simpa only [amp,A.at_zero] using! e.re
    · simpa only [amp,A.at_zero] using! e.im
  let f := fun s => (scale s - 1)*t
  have df : HasDerivAt f (2*π*t) 0 := by
    simpa [f,scale] using! ((((hasDerivAt_id' (0:ℝ)).const_mul (2*π)).exp).sub_const 1).mul_const t
  have f0 : f 0 = 0 := by simp [f,scale]
  have e := b.product (W:=A.about t) (h.time f0 df) (A.unit x)
    (by rw [f0];exact A.origin x) (fun s => A.factor t s x)
  exact C.moment.im.unique e.im
end Motion
end
end FromAxioms.CutEntropy
