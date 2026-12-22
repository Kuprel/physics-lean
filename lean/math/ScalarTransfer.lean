import math.TransferDecay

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

open scoped InnerProductSpace
noncomputable section

structure Step where
  s : ℝ
  v : Clock
  pos : 0 < s
  size : Size s v

def Step.add (a b : Step) : Step := ⟨a.s+b.s,a.v+b.v,add_pos a.pos b.pos,a.size.plus b.size⟩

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

def half (s : ℝ) (hs : 0 < s) : Step :=
  ⟨s/2,rounded (s/2),by positivity,represents _⟩

end
end Theory.ScalarTransfer
