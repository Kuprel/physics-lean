import math.WeylLift

/-!
# A strongly continuous quantum propagator from classical flow

A reference time fixes compatible phases for every pair of times.
Composition then holds exactly, including across a singular projection
to position space. Covariance determines all transition probabilities.
-/

namespace Theory.Weyl
noncomputable section
open CyclicIsometry
open scoped InnerProductSpace

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {F : Frame V}

abbrev Motion (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  ℝ → ℝ → V ≃ₗ[ℝ] V

abbrev Operators (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  ℝ → ℝ → H ≃ₗᵢ[ℂ] H

structure Canonical (F : Frame V) (M : Motion V) : Prop where
  symplectic : ∀ s t, Symplectic F (M s t)
  compose : ∀ s t r z, M t r (M s t z) = M s r z
  continuous : ∀ s z, Continuous (fun t => M s t z)

structure Quantizes (S : System F H) (M : Motion V) (U : Operators H) : Prop where
  implement : ∀ s t, S.Implements (M s t) (U s t)
  compose : ∀ s t r v, U t r (U s t v) = U s r v
  continuous : ∀ v, Continuous (fun p : ℝ × ℝ => U p.1 p.2 v)

variable {S : System F H} {M : Motion V} {U R : Operators H}

theorem Canonical.initial (h : Canonical F M) (s z) : M s s z = z :=
  (M s s).injective (h.compose s s s z)

theorem Canonical.back (h : Canonical F M) (s t z) : (M s t).symm z = M t s z := by
  apply (M s t).injective
  rw [LinearEquiv.apply_symm_apply,h.compose,h.initial]

theorem Quantizes.initial (h : Quantizes S M U) (s u) : U s s u = u :=
  (U s s).injective (h.compose s s s u)

theorem Quantizes.back (h : Quantizes S M U) (s t u) : (U s t).symm u = U t s u := by
  apply (U s t).injective
  rw [LinearIsometryEquiv.apply_symm_apply,h.compose,h.initial]

theorem Quantizes.character (h : Quantizes S M U) (hm : Canonical F M) (s t z u) :
    ⟪U s t u,S.W z (U s t u)⟫_ℂ = ⟪u,S.W (M t s z) u⟫_ℂ := by
  rw [(h.implement s t).expectation,hm.back]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [CompleteSpace H] [Nontrivial H]

theorem Canonical.quantize (h : Canonical F M) (S : System F H)
    (hr : S.Regular) (hi : S.Irreducible) : ∃ U, Quantizes S M U := by
  obtain ⟨A,ca,ha⟩ := S.lift (M 0) hr hi (h.symplectic 0) (h.continuous 0)
  let U : Operators H := fun s t => (A s).symm.trans (A t)
  refine ⟨U,?_,?_,?_⟩
  · intro s t z v
    have e := ((ha s).symm.trans (ha t)) z v
    have g : ((M 0 s).symm.trans (M 0 t)) z = M s t z := by
      rw [LinearEquiv.trans_apply,h.back,h.compose]
    rw [g] at e
    exact e
  · intro s t r v
    simp only [U,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]
  · intro v
    have d : Strong (fun p : ℝ × ℝ => A p.2) := fun w => (ca w).comp continuous_snd
    exact d.apply ((ca.inverse v).comp continuous_fst)

theorem Quantizes.transition (h : Quantizes S M U) (k : Quantizes S M R)
    (hm : Canonical F M) (hr : S.Regular) (hi : S.Irreducible) (s t : ℝ) (u v : H) :
    ‖⟪v,U s t u⟫_ℂ‖ ^ 2 = ‖⟪v,R s t u⟫_ℂ‖ ^ 2 := by
  obtain ⟨c,hc,e⟩ := S.phase_unique hr hi (hm.symplectic s t)
    (h.implement s t) (k.implement s t)
  rw [e,inner_smul_right,norm_mul,hc,one_mul]

end
end Theory.Weyl
