import FromAxioms.ShearContinuity

/-!
# A frequency of the shear action

The bicommutant of commuting translations is a commutative complex
Banach algebra. A character on it selects a frequency. Extending its
linear functional lets us evaluate averages of the operators. Lifting
a continuous circle character through the exponential covering gives
an additive real phase, hence a real linear functional on the plane.
-/

namespace FromAxioms.PlaneCharacter
open MeasureTheory SpinLittle LittleCyclic RadialAverage
noncomputable section

theorem frequency (f : ℂ → ℂ) (c : Continuous f) (one : f 0 = 1)
    (add : ∀ u v, f (u+v) = f u * f v) (unit : ∀ u, ‖f u‖ = 1) :
    ∃ w : ℂ, ∀ u, f u = Complex.exp (↑(u*w).re * Complex.I) := by
  let g : C(ℂ,Circle) := ⟨fun x => ⟨f x,mem_sphere_zero_iff_norm.mpr (unit x)⟩,
    c.subtype_mk _⟩
  obtain ⟨F,⟨zero,eq⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g 0 0
    (Circle.ext (by rw [Circle.exp_zero]; exact one.symm))
  have e (x : ℂ) : Circle.exp (F x) = g x := congrFun eq x
  have a (x y : ℂ) : F (x+y) = F x + F y := by
    have same : (fun t => F (x+t)) = fun t => F x + F t := by
      apply Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) _ 0 (by simp [zero])
      funext t
      rw [Function.comp_apply,Function.comp_apply,Circle.exp_add,e,e,e]
      exact Circle.ext (add _ _)
    exact congrFun same y
  let L := AddMonoidHom.toRealLinearMap (⟨⟨⇑F,zero⟩,a⟩ : ℂ →+ ℝ) F.continuous
  refine ⟨(L 1:ℂ) - (L Complex.I:ℂ) * Complex.I,fun u => ?_⟩
  have d : u.re • (1:ℂ) + u.im • Complex.I = u := by
    rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
  have v := congrArg L d
  simp only [map_add,map_smul,smul_eq_mul] at v
  have p : (u * ((L 1:ℂ) - (L Complex.I:ℂ) * Complex.I)).re = F u := by
    simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im]
    change _ = L u
    rw [← v]
    ring
  rw [p,← Circle.coe_exp,e]
  rfl

section Algebra
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [Nontrivial B]
    [NormOneClass B]

theorem functional (s : Set B) (comm : ∀ a ∈ s, ∀ b ∈ s, a*b = b*a) :
    ∃ φ : B →L[ℂ] ℂ, ‖φ‖ = 1 ∧ φ 1 = 1 ∧ ∀ a ∈ s, ∀ b ∈ s, φ (a*b) = φ a * φ b := by
  let A := Subalgebra.centralizer ℂ (Set.centralizer s)
  have sub : s ⊆ (A : Set B) := by
    intro a ha
    exact (Subalgebra.mem_centralizer_iff ℂ).mpr fun b hb =>
      ((Set.mem_centralizer_iff.mp hb) a ha).symm
  have closed : IsClosed (A : Set B) := Set.isClosed_centralizer _
  let : CompleteSpace A := closed.completeSpace_coe
  have ab (x y : A) : x*y = y*x := by
    apply Subtype.ext
    exact (Subalgebra.mem_centralizer_iff ℂ).mp y.property _ (Set.mem_centralizer_iff.mpr
      fun a ha => (Subalgebra.mem_centralizer_iff ℂ).mp x.property a
        (Set.mem_centralizer_iff.mpr fun b hb => comm b hb a ha))
  let : NormedCommRing A := { (inferInstance : NormedRing A) with mul_comm := ab }
  let : NormOneClass A := ⟨norm_one (α := B)⟩
  obtain ⟨χ,_⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero (not_isUnit_zero (M₀ := ↥A))
  let ψ := WeakDual.CharacterSpace.toAlgHom χ
  obtain ⟨φ,e,n⟩ := exists_extension_norm_eq A.toSubmodule ψ.toContinuousLinearMap
  have h (x : A) : φ x.val = ψ x := e x
  refine ⟨φ,n.trans ψ.toContinuousLinearMap_norm,(h 1).trans (map_one ψ),?_⟩
  intro a ha b hb
  let x : A := ⟨a,sub ha⟩
  let y : A := ⟨b,sub hb⟩
  exact (h (x*y)).trans ((map_mul ψ x y).trans (congrArg₂ (· * ·) (h x).symm (h y).symm))

end Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] {V : Unitary ↥Light H}

theorem select (strong : ∀ x, Continuous fun A => V A x) (cyc : Cyclic V) :
    ∃ (φ : (H →L[ℂ] H) →L[ℂ] ℂ) (w : ℂ), φ 1 = 1 ∧
      ∀ u, φ (S V u) = Complex.exp (↑(u*w).re * Complex.I) := by
  obtain ⟨φ,n,one,mul⟩ := functional (Set.range (S V)) (by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    rw [← S_add,← S_add,add_comm])
  let f (u : ℂ) := φ (S V u)
  have zero : f 0 = 1 := by unfold f; rw [S_zero,one]
  have add (u v : ℂ) : f (u+v) = f u * f v := by
    unfold f
    rw [S_add]
    exact mul _ (Set.mem_range_self _) _ (Set.mem_range_self _)
  have le (u : ℂ) : ‖f u‖ ≤ 1 := by
    have h : ‖S V u‖ = 1 := (V _).norm_toContinuousLinearMap
    exact (φ.le_opNorm _).trans_eq (by rw [n,h,one_mul])
  have unit (u : ℂ) : ‖f u‖ = 1 := by
    have h := congrArg norm (add u (-u))
    rw [add_neg_cancel,zero,norm_one,norm_mul] at h
    exact le_antisymm (le u) (h.le.trans (mul_le_of_le_one_right (norm_nonneg _) (le _)))
  obtain ⟨w,t⟩ := frequency f (φ.continuous.comp (ShearContinuity.norm_continuous strong cyc))
    zero add unit
  exact ⟨φ,w,one,t⟩

end
end FromAxioms.PlaneCharacter
