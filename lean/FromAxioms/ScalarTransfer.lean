import FromAxioms.TransferDecay

/-!
# A gapped transfer operator from the scalar bulk state

Complete the real reflected space of centered positive-time words.
The operator associated to a forward clock is self-adjoint on that
completion. Its norm bound holds on the entire space, including limits
of finite sums. Squaring a half-step gives a positive transfer operator.

No continuous-time Hamiltonian is inferred merely from the norm of
one transfer operator.
-/
namespace FromAxioms.ScalarTransfer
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

structure Step where
  s : ℝ
  v : Clock
  pos : 0 < s
  size : Size s v

def Step.add (a b : Step) : Step := ⟨a.s+b.s,a.v+b.v,add_pos a.pos b.pos,a.size.plus b.size⟩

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

structure Space {E : Type} [AddCommGroup E] [Module ℝ E]
    (C : PreInnerProductSpace.Core ℝ E) (L : Step → Module.End ℝ E) where
  H : Type
  [norm : NormedAddCommGroup H]
  [innerSpace : InnerProductSpace ℝ H]
  [complete : CompleteSpace H]
  j : E →ₗ[ℝ] H
  dense : DenseRange j
  gram : ∀ x y, ⟪j x,j y⟫_ℝ = C.inner x y
  U : Step → H →L[ℝ] H
  action : ∀ a x, U a (j x) = j (L a x)
  bound : ∀ a, ‖U a‖ ≤ exp (-a.s/16)

attribute [instance] Space.norm Space.innerSpace Space.complete

def complete {E : Type} [AddCommGroup E] [Module ℝ E]
    (C : PreInnerProductSpace.Core ℝ E) (L : Step → Module.End ℝ E)
    (bnd : ∀ a x, C.inner (L a x) (L a x) ≤ C.inner x x * exp (-a.s/16)^2) :
    Space C L := by
  letI : PreInnerProductSpace.Core ℝ E := C
  letI : SeminormedAddCommGroup E :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ E := InnerProductSpace.ofCore C
  have b (a : Step) (x : E) : ‖L a x‖ ≤ exp (-a.s/16)*‖x‖ := by
    have q : ⟪L a x,L a x⟫_ℝ ≤ ⟪x,x⟫_ℝ * exp (-a.s/16)^2 := bnd a x
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at q
    exact le_of_sq_le_sq (by rw [mul_pow,mul_comm]; exact q) (by positivity)
  let V (a : Step) := (L a).mkContinuous (exp (-a.s/16)) (b a)
  refine {
    H := Completion E
    j := (Completion.toComplₗᵢ : E →ₗᵢ[ℝ] Completion E).toLinearMap
    dense := Completion.denseRange_coe
    gram := fun x y => Completion.inner_coe x y
    U := fun a => (V a).completion
    action := fun a x => (V a).completion_apply_coe x
    bound := fun a => (V a).completion.opNorm_le_bound (exp_pos _).le ?_ }
  intro x
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x =>
    rw [ContinuousLinearMap.completion_apply_coe,Completion.norm_coe,Completion.norm_coe]
    exact b a x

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

def half (s : ℝ) (hs : 0 < s) : Step :=
  ⟨s/2,rounded (s/2),by positivity,represents _⟩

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
end FromAxioms.ScalarTransfer
