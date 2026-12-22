import math.ScalarTransfer
import physics.TransferDecay

/-!
# A gapped transfer operator from the scalar bulk state

Complete the real reflected space of centered positive-time words.
The operator associated to a forward clock is self-adjoint on that
completion. Its norm bound holds on the entire space, including limits
of finite sums. Squaring a half-step gives a positive transfer operator.

No continuous-time Hamiltonian is inferred merely from the norm of
one transfer operator.
-/
namespace Theory.ScalarTransfer
open BulkState PositiveTime ForwardShift UniformSpace Real
open SmearFourth (Weak)
open scoped InnerProductSpace
noncomputable section
variable {t : ℝ} (ht : Weak t)

def words : Submodule ℝ (algebra ht) where
  carrier := {x | Future ht x}
  add_mem' := Future.add
  zero_mem' := Future.zero
  smul_mem' c _ p := p.scale c

@[instance_reducible] def core : PreInnerProductSpace.Core ℝ (words ht) where
  inner x y := pairing ht x.val y.val
  conj_inner_symm x y := PositiveTime.symm ht y.val x.val
  re_inner_nonneg x := PositiveTime.positive ht x.property
  add_left x y z := by
    change pairing ht (x.val+y.val) z.val = _
    simp [pairing,add_mul]
  smul_left x y a := by
    change pairing ht (a • x.val) y.val = a * pairing ht x.val y.val
    simp [pairing]

def shift (a : Step) : words ht →ₗ[ℝ] words ht :=
  ((T ht a.v).comp (words ht).subtype).codRestrict (words ht)
    (fun x => future ht a.size x.property)

theorem chain (a b : Step) (x : words ht) :
    shift ht (a.add b) x = shift ht a (shift ht b x) :=
  Subtype.ext (ForwardShift.plus ht a.v b.v x.val)

theorem symmetric (a : Step) (x y : words ht) :
    (core ht).inner (shift ht a x) y = (core ht).inner x (shift ht a y) :=
  symmetry ht a.v x.val y.val

theorem contract (a : Step) (x : words ht) :
    (core ht).inner (shift ht a x) (shift ht a x) ≤
    (core ht).inner x x * exp (-a.s/16)^2 :=
  TransferDecay.contraction ht x.property a.pos a.size

abbrev Model := Space (core ht) (shift ht)
def build : Model ht := complete (core ht) (shift ht) (contract ht)

namespace Space
variable {ht} (A : Model ht)

theorem compose (a b : Step) (x : A.H) : A.U (a.add b) x = A.U a (A.U b x) := by
  refine A.dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro y
  simp only [A.action,chain]

theorem adjoint (a : Step) : IsSelfAdjoint (A.U a) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪A.U a x,y⟫_ℝ = ⟪x,A.U a y⟫_ℝ
  refine A.dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro u
  refine A.dense.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro v
  rw [A.action,A.action,A.gram,A.gram]
  exact symmetric ht a u v

theorem positive (a : Step) (x : A.H) : 0 ≤ ⟪x,A.U (a.add a) x⟫_ℝ := by
  rw [A.compose]
  have p := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (A.adjoint a)
  have u : ⟪A.U a x,A.U a x⟫_ℝ = ⟪x,A.U a (A.U a x)⟫_ℝ := p x _
  rw [← u,real_inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem exclude [Nontrivial A.H] (a : Step) {r : ℝ} (p : exp (-a.s/16) < |r|) :
    r ∉ spectrum ℝ (A.U a) := by
  intro h
  have k := spectrum.norm_le_norm_of_mem h
  rw [Real.norm_eq_abs] at k
  exact p.not_ge (k.trans (A.bound a))
end Space

def transfer (A : Model ht) (s : ℝ) (hs : 0 < s) :=
  A.U ((half s hs).add (half s hs))

theorem gap (s : ℝ) (hs : 0 < s) :
    let A := build ht
    IsSelfAdjoint (transfer ht A s hs) ∧
    (∀ x, 0 ≤ ⟪x,transfer ht A s hs x⟫_ℝ) ∧
    ‖transfer ht A s hs‖ ≤ exp (-s/16) ∧ exp (-s/16) < 1 := by
  let A := build ht
  refine ⟨A.adjoint _,A.positive _,?_,exp_lt_one_iff.mpr (by linarith)⟩
  have b := A.bound ((half s hs).add (half s hs))
  refine b.trans_eq ?_
  change exp (-(s/2+s/2)/16) = _
  rw [add_halves]

end
end Theory.ScalarTransfer
