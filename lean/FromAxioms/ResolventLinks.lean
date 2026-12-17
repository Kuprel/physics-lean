import FromAxioms.GraphReciprocity
import FromAxioms.ResolventOrbit

/-!
# Calculus on two relative graphs

A link records the input and output of the closed relative Tomita
operator. We use only its graph, so products are expressed by
intermediate vectors and all domain conditions remain explicit.
-/
namespace FromAxioms.RelativeGraph.Resolvent
noncomputable section
open DoubleCommutant Submodule Set
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {a b c x y u v : H} {B X Y : H →L[ℂ] H}

open CutEntropy

structure Standard (M : VonNeumannAlgebra H) (a : H) : Prop where
  here : Cyclic M.toStarSubalgebra a
  there : Cyclic M.commutant.toStarSubalgebra a

theorem Standard.swap (h : Standard M a) : Standard M.commutant a := by
  refine ⟨h.there,?_⟩
  rw [VonNeumannAlgebra.commutant_commutant]
  exact h.here

def Link (M : VonNeumannAlgebra H) (a b x y : H) :=
  vec x y ∈ graph M.toStarSubalgebra a b

theorem link (a b : H) (h : B ∈ M) : Link M a b (B a) (star B b) :=
  generator (f:=direct M.toStarSubalgebra a) (x:=b) ⟨B,h⟩

namespace Link

theorem continuous_pair {K : Type*} [TopologicalSpace K] {f g : K → H}
    (hf : Continuous f) (hg : Continuous g) :
    IsClosed {z | Link M a b (f z) (g z)} :=
  (Submodule.isClosed_topologicalClosure _).preimage (vec_cont hf hg)

theorem induction (h : Link M a b x y) {P : H → H → Prop}
    (closed : IsClosed {z : Pair H | P z.ofLp.1 z.ofLp.2})
    (base : ∀ T ∈ M, P (T a) (star T b)) : P x y := by
  have incl : (graph M.toStarSubalgebra a b : Set (Pair H)) ⊆
      {z | P z.ofLp.1 z.ofLp.2} := by
    apply closure_minimal _ closed
    intro z hz
    obtain ⟨T,rfl⟩ := realized (M:=M.toStarSubalgebra) (a:=a) (x:=b) hz
    exact base _ T.property
  exact @incl (vec x y) h

theorem flip (h : Link M a b x y) : Link M b a y x := by
  refine h.induction (P:=fun u v => Link M b a v u)
    (continuous_pair (continuous_snd.comp flat.continuous)
      (continuous_fst.comp flat.continuous)) ?_
  intro T ht
  simpa only [star_star] using link b a (star_mem ht)

theorem add {z w : H} (h : Link M a b x y) (k : Link M a b z w) :
    Link M a b (x+z) (y+w) := by
  unfold Link
  rw [show vec (x+z) (y+w) = vec x y + vec z w by
    apply WithLp.ofLp_injective; simp [vec]]
  exact add_mem h k

theorem sub {z w : H} (h : Link M a b x y) (k : Link M a b z w) :
    Link M a b (x-z) (y-w) := by
  unfold Link
  rw [show vec (x-z) (y-w) = vec x y - vec z w by
    apply WithLp.ofLp_injective; simp [vec]]
  exact sub_mem h k

theorem adjoint (h : Link M a b x y) (k : Link M.commutant a b u v) :
    ⟪y,u⟫_ℂ = ⟪v,x⟫_ℂ := by
  refine h.induction (P:=fun x y => ⟪y,u⟫_ℂ = ⟪v,x⟫_ℂ)
    (isClosed_eq ((continuous_snd.comp flat.continuous).inner continuous_const)
      (continuous_const.inner (continuous_fst.comp flat.continuous))) ?_
  intro T ht
  refine k.induction (P:=fun u v => ⟪star T b,u⟫_ℂ = ⟪v,T a⟫_ℂ)
    (isClosed_eq (continuous_const.inner (continuous_fst.comp flat.continuous))
      ((continuous_snd.comp flat.continuous).inner continuous_const)) ?_
  intro Y hy
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,
    ← mul_apply_eq_comp,← mul_apply_eq_comp,VonNeumannAlgebra.mem_commutant_iff.mp hy T ht]

theorem unique (ha : Standard M a) (h : Link M a b x y) (k : Link M a b x v) :
    y = v := by
  apply sub_eq_zero.mp
  apply ha.there.right
  intro Y hy
  rw [inner_sub_left,h.adjoint (link a b (M:=M.commutant) hy),
    k.adjoint (link a b (M:=M.commutant) hy),sub_self]

theorem coordinate (h : Link M a b x y) (k : Link M.commutant a b y v)
    (ha : Standard M a) : compression M.toStarSubalgebra a b (x+v) = x := by
  let G := graph M.toStarSubalgebra a b
  have e : vec (x+v) 0 = vec x y + reflect (vec v y) := by
    apply WithLp.ofLp_injective
    simp [vec,reflect]
  have j := G.starProjection_apply_eq_zero_iff.mpr (reflect_back ha.here k.flip)
  change (G.starProjection (vec (x+v) 0)).ofLp.1 = _
  rw [e,map_add,j,add_zero,starProjection_eq_self_iff.mpr h]
  rfl

end Link

def C (M : VonNeumannAlgebra H) (a b : H) := compression M.toStarSubalgebra a b

def second (M : VonNeumannAlgebra H) (a b z : H) :=
  ((graph M.toStarSubalgebra a b).starProjection (vec z 0)).ofLp.2

theorem continuous_second (M : VonNeumannAlgebra H) (a b : H) :
    Continuous (second M a b) :=
  continuous_snd.comp (flat.continuous.comp ((graph M.toStarSubalgebra a b).starProjection.continuous.comp
    (vec_cont continuous_id continuous_const)))

theorem first_link (M : VonNeumannAlgebra H) (a b u : H) :
    Link M a b (C M a b u) (second M a b u) :=
  (graph M.toStarSubalgebra a b).starProjection_apply_mem (vec u 0)

theorem second_link (h : Standard M a) (b u : H) :
    Link M.commutant a b (second M a b u) (u-C M a b u) := by
  let G := graph M.toStarSubalgebra a b
  have e : reflect (vec u 0 - G.starProjection (vec u 0)) =
      vec (u - C M a b u) (second M a b u) := by
    apply WithLp.ofLp_injective
    change (u - _, -(0 - (G.starProjection (vec u 0)).ofLp.2)) = _
    rw [zero_sub,neg_neg]
    rfl
  have d := reflect_mem h.here (sub_starProjection_mem_orthogonal (K:=G) (vec u 0))
  rw [e] at d
  exact Link.flip d

theorem C_opposite (ha : Standard M a) (b : H) : C M.commutant b a = 1 - C M a b :=
  reciprocal ha.here b

theorem link_iff (ha : Standard M a) :
    (∃ v, Link M a b x v ∧ Link M.commutant a b v y) ↔ C M a b (x+y) = x := by
  constructor
  · rintro ⟨v,h,k⟩
    exact h.coordinate k ha
  intro h
  have e := first_link M a b (x+y)
  have f := second_link ha b (x+y)
  rw [h] at e f
  rw [add_sub_cancel_left] at f
  exact ⟨_,e,f⟩

end
end FromAxioms.RelativeGraph.Resolvent
