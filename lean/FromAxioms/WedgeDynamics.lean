import FromAxioms.WedgeGroup

/-!
# Geometric action on observables

Boost conjugation preserves the double commutant and acts on every
smeared Weyl operator by the Lorentz transformation of its test
function. Write the two analytic edges as ordered operator products.
-/

namespace FromAxioms.WedgeDynamics
noncomputable section
open WedgeTest WedgeBoost WedgeCorrelation WeylVacuum WedgeGroup ModularStrip Stone
open scoped InnerProductSpace Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {S : Spectrum} (V : Vacuum S E)

def evolve (t : ℝ) (A : E →L[ℂ] E) : E →L[ℂ] E :=
  ((U V).U t).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp ((U V).U (-t)).toContinuousLinearEquiv.toContinuousLinearMap)

theorem apply_evolve (t : ℝ) (A : E →L[ℂ] E) (x : E) :
    evolve V t A x = (U V).U t (A ((U V).U (-t) x)) := rfl

theorem undo (t : ℝ) (x : E) : (U V).U t ((U V).U (-t) x) = x := by
  rw [← (U V).add,add_neg_cancel,(U V).zero]

theorem mul (t : ℝ) (A B : E →L[ℂ] E) :
    evolve V t (A*B) = evolve V t A * evolve V t B := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [mul_apply_eq_comp,apply_evolve,← (U V).add,neg_add_cancel,(U V).zero]

theorem inverse (t : ℝ) (A : E →L[ℂ] E) : evolve V t (evolve V (-t) A) = A := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [apply_evolve,neg_neg,← (U V).add,add_neg_cancel,(U V).zero]

theorem covariance (t : ℝ) (f : Test) (x : E) :
    (U V).U t (V.W f x) = V.W (act (rapidity t) f) ((U V).U t x) := by
  let T := ((U V).U t).toContinuousLinearEquiv.toContinuousLinearMap
  let L := T.comp (V.W f)
  let R := (V.W (act (rapidity t) f)).comp T
  have h (g : Test) : L (vector V g) = R (vector V g) := by
    change (U V).U t (V.W f (V.W g V.Ω)) = V.W _ ((U V).U t (vector V g))
    rw [vacuum_vector,← mul_apply_eq_comp,V.weyl,smul_apply,map_smul,
      show (U V).U t (V.W (f+g) V.Ω) = _ from vacuum_vector V t (f+g)]
    unfold vector
    rw [← mul_apply_eq_comp,V.weyl,smul_apply,factor,factor,invariant]
    rfl
  have c := CyclicIsometry.full V.cyclic
    (S := LinearMap.eqLocus L.toLinearMap R.toLinearMap) (isClosed_eq L.continuous R.continuous) h
  exact show x ∈ LinearMap.eqLocus L.toLinearMap R.toLinearMap by rw [c]; exact Submodule.mem_top

theorem geometric (t : ℝ) (f : Test) : evolve V t (V.W f) = V.W (act (rapidity t) f) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [apply_evolve,covariance,undo]

theorem commutant (t : ℝ) {A : E →L[ℂ] E} (ha : A ∈ (Set.range V.W).centralizer) :
    evolve V t A ∈ (Set.range V.W).centralizer := by
  rintro _ ⟨f,rfl⟩
  have h := congrArg (evolve V t) (ha _ (show evolve V (-t) (V.W f) ∈ Set.range V.W from
    ⟨_,(geometric V (-t) f).symm⟩))
  rwa [mul,mul,inverse] at h

theorem preserves (t : ℝ) {A : E →L[ℂ] E} (ha : A ∈ algebra V) :
    evolve V t A ∈ algebra V := by
  apply (VacuumAlgebra.mem (family V)).mpr
  intro B hb
  have h := congrArg (evolve V t)
    (((VacuumAlgebra.mem (family V)).mp ha) _ (commutant V (-t) hb))
  rwa [mul,mul,inverse] at h

def expect (A : E →L[ℂ] E) : ℂ := ⟪V.Ω,A V.Ω⟫_ℂ

theorem kms {A B : E →L[ℂ] E} (ha : A ∈ algebra V) (hb : B ∈ algebra V) :
    Boundary (fun t => expect V (A * evolve V t B)) (fun t => expect V (evolve V t B * A)) := by
  obtain ⟨F,h,l,r⟩ := all_pairs V (star_mem ha) hb
  refine ⟨F,h,fun t => ?_,fun t => ?_⟩
  · simp only [l,VacuumAlgebra.pair,expect,mul_apply_eq_comp,apply_evolve,fixed,
      ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  simp only [r,VacuumAlgebra.pair,star_star,expect,mul_apply_eq_comp,apply_evolve]
  rw [Stone.move (U V) V.Ω,fixed,← ContinuousLinearMap.adjoint_inner_left B,
    ← ContinuousLinearMap.star_eq_adjoint,Stone.move,neg_neg]

end
end FromAxioms.WedgeDynamics
