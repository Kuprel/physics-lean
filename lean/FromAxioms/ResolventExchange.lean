import FromAxioms.ResolventTrial

/-!
# An identity between the two relative graphs

In the van Daele identity the third vector a is arbitrary. In
particular, the operator X solving the resolvent equation depends
only on the two row vectors b and c. The passage from algebra
vectors to two simultaneous domains uses the optimizer once more.
-/
namespace FromAxioms.RelativeGraph.Resolvent
noncomputable section
open DoubleCommutant Submodule Set
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {a b c x y u v : H} {B X Y : H →L[ℂ] H}

namespace Triple

variable {l : ℝ} {x₁ x₂ x₃ y₁ y₂ : H}

theorem algebra (h : Triple M b c l Y X) {P Q : H →L[ℂ] H}
    (hp : P ∈ M) (hq : Q ∈ M) : ⟪Q c,Y (P b)⟫_ℂ =
      (l:ℂ)*⟪Q c,P (star X c)⟫_ℂ + (l:ℂ)⁻¹*⟪Q (X b),P b⟫_ℂ := by
  have e := h.2.2 (star P * Q) (mul_mem (star_mem hp) hq)
  have k := VonNeumannAlgebra.mem_commutant_iff.mp h.2.1 P hp
  rw [star_mul,star_star,mul_apply_eq_comp,mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint P,ContinuousLinearMap.star_eq_adjoint Q,
    ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right,← mul_apply_eq_comp P Y,k,
    mul_apply_eq_comp] at e
  exact e

theorem core (h : Triple M b c l Y X) {P : H →L[ℂ] H} (hp : P ∈ M)
    (r : Link M.commutant a b (P b) x₂)
    (k : Link M c a y y₁) (s : Link M.commutant a c y y₂) :
    ⟪y,Y (P b)⟫_ℂ =
      (l:ℂ)*⟪X (star P a),y₂⟫_ℂ + (l:ℂ)⁻¹*⟪X x₂,y₁⟫_ℂ := by
  have f : ⟪y,Y (P b)⟫_ℂ =
      (l:ℂ)*⟪y,P (star X c)⟫_ℂ + (l:ℂ)⁻¹*⟪X x₂,y₁⟫_ℂ := by
    apply k.induction (P:=fun u v => ⟪u,Y (P b)⟫_ℂ =
      (l:ℂ)*⟪u,P (star X c)⟫_ℂ + (l:ℂ)⁻¹*⟪X x₂,v⟫_ℂ)
    · have p : Continuous (fun z : Pair H => z.ofLp.1) := continuous_fst.comp flat.continuous
      have q : Continuous (fun z : Pair H => z.ofLp.2) := continuous_snd.comp flat.continuous
      exact isClosed_eq (p.inner continuous_const)
        ((continuous_const.mul (p.inner continuous_const)).add
          (continuous_const.mul (continuous_const.inner q)))
    intro Q hq
    have v := (link a b (M:=M) (B:=star X * star Q)
      (mul_mem (star_mem h.1) (star_mem hq))).adjoint r
    rw [star_mul,star_star,star_star,mul_apply_eq_comp,mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint X,ContinuousLinearMap.adjoint_inner_right] at v
    rw [h.algebra hp hq,v]
  have v := (link a c (M:=M) (B:=X * star P) (mul_mem h.1 (star_mem hp))).adjoint s
  rw [star_mul,star_star,mul_apply_eq_comp,mul_apply_eq_comp] at v
  have k := congrArg (starRingEnd ℂ) v
  rw [inner_conj_symm,inner_conj_symm] at k
  rw [f,k]

/-- Read the two coordinates from the graph based at the standard
column. The row b need not be cyclic or separating. -/
theorem read_pair (ha : Standard M a)
    (p : Link M b a x x₁) (d : Link M.commutant b a x₁ x₃) :
    (x+x₃) - C M.commutant a b (x+x₃) = x ∧
      second M.commutant a b (x+x₃) = x₁ := by
  have k : Link M.commutant.commutant a b x₁ x := by
    rw [VonNeumannAlgebra.commutant_commutant]
    exact p.flip
  have e : C M.commutant a b (x+x₃) = x₃ := by
    rw [add_comm]
    exact d.flip.coordinate k ha.swap
  refine ⟨by rw [e,add_sub_cancel_right],?_⟩
  have t := first_link M.commutant a b (x+x₃)
  rw [e] at t
  exact t.unique ha.swap d.flip

theorem identity (h : Triple M b c l Y X) (ha : Standard M a)
    (p : Link M b a x x₁) (r : Link M.commutant a b x x₂)
    (d : Link M.commutant b a x₁ x₃)
    (k : Link M c a y y₁) (s : Link M.commutant a c y y₂) :
    ⟪y,Y x⟫_ℂ = (l:ℂ)*⟪X x₁,y₂⟫_ℂ + (l:ℂ)⁻¹*⟪X x₂,y₁⟫_ℂ := by
  let D := (1 : H →L[ℂ] H) - C M.commutant a b
  let E := second M.commutant a b
  let P := fun z w : H => ⟪y,Y (D z)⟫_ℂ =
    (l:ℂ)*⟪X (E z),y₂⟫_ℂ + (l:ℂ)⁻¹*⟪X (w-E z),y₁⟫_ℂ
  have g : P (x+x₃) (x₂+x₁) := by
    apply (r.add d.flip).induction (P:=P)
    · have z : Continuous (fun z : Pair H => z.ofLp.1) := continuous_fst.comp flat.continuous
      have w : Continuous (fun z : Pair H => z.ofLp.2) := continuous_snd.comp flat.continuous
      have e := (continuous_second M.commutant a b).comp z
      exact isClosed_eq (continuous_const.inner (Y.continuous.comp (D.continuous.comp z)))
        ((continuous_const.mul ((X.continuous.comp e).inner continuous_const)).add
          (continuous_const.mul ((X.continuous.comp (w.sub e)).inner continuous_const)))
    intro Z hz
    obtain ⟨B,hB,e,_⟩ := optimize ha (Y:=star Z) (star_mem hz) b
    have t := second_link ha b (star Z b)
    have f := first_link M a b (star Z b)
    rw [← e] at t f
    rw [f.unique ha (link a b hB)] at t
    have j := (link a b (M:=M.commutant) hz).sub t
    rw [sub_sub_cancel] at j
    have q := read_pair ha (link a b hB).flip j.flip
    rw [show star B b + (Z a - star B b) = Z a by abel] at q
    change D (Z a) = star B b ∧ E (Z a) = B a at q
    unfold P
    rw [q.1,q.2]
    have m := h.core (P:=star B) (star_mem hB) t k s
    rwa [star_star] at m
  have q := read_pair ha p d
  change D (x+x₃) = x ∧ E (x+x₃) = x₁ at q
  unfold P at g
  rwa [q.1,q.2,add_sub_cancel_right] at g

end Triple

end
end FromAxioms.RelativeGraph.Resolvent
