import FromAxioms.UnitarySchur

/-!
# The full commutant of an irreducible unitary action

Apply the self-adjoint case to the Hermitian and skew-Hermitian parts.
-/

namespace FromAxioms.ComplexSchur
open LittleCyclic UnitarySchur Complex
noncomputable section

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {V : Unitary G H}

theorem commute_star (A : H →L[ℂ] H) (a : ∀ g, Commute A (op V g)) (g : G) :
    Commute (star A) (op V g) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro z
  obtain ⟨y,rfl⟩ := (V g).surjective z
  change inner ℂ (ContinuousLinearMap.adjoint A (V g x)) (V g y) =
    inner ℂ (V g (ContinuousLinearMap.adjoint A x)) (V g y)
  have e : A (V g y) = V g (A y) := congrArg (fun B : H →L[ℂ] H => B y) (a g).eq
  rw [(V g).inner_map_map,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left,e,(V g).inner_map_map]

theorem scalar [Nontrivial H] (cyc : Cyclic V) (A : H →L[ℂ] H)
    (a : ∀ g, Commute A (op V g)) : ∃ c : ℂ, A = c • (1 : H →L[ℂ] H) := by
  have aux (B : H →L[ℂ] H) (b : ∀ g, Commute B (op V g)) :
      ∃ c : ℂ, B + star B = c • (1 : H →L[ℂ] H) := by
    obtain ⟨c,h⟩ := UnitarySchur.scalar cyc _ (IsSelfAdjoint.add_star_self B)
      (fun g => (b g).add_left (commute_star B b g))
    exact ⟨c,by rw [Complex.coe_smul,h]⟩
  obtain ⟨c,u⟩ := aux A a
  obtain ⟨d,v⟩ := aux (I • A) (fun g => (a g).smul_left I)
  rw [star_smul,Complex.star_def,conj_I,neg_smul] at v
  have e := congrArg (I • ·) v
  simp only [smul_add,smul_neg,smul_smul,I_mul_I,neg_smul,one_smul,neg_neg] at e
  refine ⟨(c - I*d)/2,?_⟩
  rw [div_eq_inv_mul,← smul_smul,sub_smul,← u,← e]
  module

end
end FromAxioms.ComplexSchur
