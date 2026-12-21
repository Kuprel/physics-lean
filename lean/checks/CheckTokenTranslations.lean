import checks.CheckTokenWords

/-!
# From word transport to the joint spectral projections

Translations have a common pullback even on different label spaces.
The spectral representation and uniqueness of characteristic functions
identify every diagonal measure. Polarization recovers the action of
every Borel projection on the whole Hilbert space.
-/
namespace WilsonPublicCheck.TokenWords
noncomputable section
set_option autoImplicit false
open Theory Set Function YangMills MeasureTheory
open scoped InnerProductSpace

variable {I : Type} {H K : HilbertSpace} {L R : FieldLabels}
  {A : WightmanTheory H L} {B : WightmanTheory K R}
  {a : I → L.carrier} {b : I → R.carrier} {V : H.carrier ≃ₗᵢ[ℂ] K.carrier}

def Fixed (A : WightmanTheory H L) :=
  ∀ z v, A.poincare.onLabels (A.poincare.pureTranslation z) v = v

def shiftTest (A : WightmanTheory H L) (z : Spacetime) :=
  A.poincare.onTests (A.poincare.pureTranslation z)

theorem shift_unique (A : WightmanTheory H L) (B : WightmanTheory K R) (z : Spacetime) :
    shiftTest A z = shiftTest B z := by
  funext f
  apply SchwartzMap.ext
  intro x
  rw [shiftTest,shiftTest,A.poincare.pullback,B.poincare.pullback,
    (A.poincare.translationCoordinates z).1,(A.poincare.translationCoordinates z).2,
    (B.poincare.translationCoordinates z).1,(B.poincare.translationCoordinates z).2]

theorem shift_vector (a : I → L.carrier) (p : A.Axioms) (k : Fixed A)
    (z : Spacetime) (w : Word I) :
    A.translations.operator z (vector A a w).val =
      (vector A a (w.map fun v => (v.1,shiftTest A z v.2))).val := by
  unfold vector
  rw [translation_word A p k]
  simp only [interpret,moveWord,List.map_map,Function.comp_def,shiftTest]

def Transports (A : WightmanTheory H L) (B : WightmanTheory K R)
    (V : H.carrier ≃ₗᵢ[ℂ] K.carrier) :=
  ∀ z x, V (A.translations.operator z x) = B.translations.operator z (V x)

theorem Matches.transports (m : Matches A B a b V)
    (p : A.Axioms) (q : B.Axioms) (k : Fixed A) (l : Fixed B)
    (s : Surjective a) : Transports A B V := by
  intro z x
  apply CyclicDomain.bounded (presents A a p s) (V := V) (w := vector B b) m
  intro w
  rw [shift_vector a p k,shift_vector b q l,shift_unique A B]
  exact m _

theorem Transports.diagonal (u : Transports A B V) (p : A.Axioms) (q : B.Axioms)
    (x : H.carrier) :
    A.energyMomentum.diagonal x = B.energyMomentum.diagonal (V x) := by
  apply Measure.ext_of_charFun
  funext z
  rw [p.w0.spectralRepresentation,q.w0.spectralRepresentation,← u, V.inner_map_map]

theorem Transports.project (u : Transports A B V) (p : A.Axioms) (q : B.Axioms)
    {s : Set Spacetime} (h : MeasurableSet s) (x : H.carrier) :
    V (A.energyMomentum.projection s x) = B.energyMomentum.projection s (V x) := by
  apply CyclicDomain.diagonal
  intro y
  rw [← A.energyMomentum.diagonalIdentity h,← B.energyMomentum.diagonalIdentity h,
    u.diagonal p q]

theorem Transports.null (u : Transports A B V) (p : A.Axioms) (q : B.Axioms)
    {s : Set Spacetime} (h : MeasurableSet s) :
    A.energyMomentum.projection s = 0 ↔ B.energyMomentum.projection s = 0 := by
  constructor
  · intro z
    ext y
    obtain ⟨x,rfl⟩ := V.surjective y
    rw [← u.project p q h,z,zero_apply,map_zero,zero_apply]
  intro z
  ext x
  apply V.injective
  rw [u.project p q h,z,zero_apply,zero_apply,map_zero]

def levels (A : WightmanTheory H L) :=
  closure (⋃ x, ((A.energyMomentum.diagonal x).map time).support)

def gap (A : WightmanTheory H L) : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧ A.energyMomentum.projection (time ⁻¹' Ioc 0 Δ) = 0

theorem Transports.levels_eq (u : Transports A B V) (p : A.Axioms) (q : B.Axioms) :
    levels A = levels B := by
  unfold levels
  simp_rw [u.diagonal p q]
  rw [V.surjective.iUnion_comp (fun x => ((B.energyMomentum.diagonal x).map time).support)]

theorem Transports.gap_iff (u : Transports A B V) (p : A.Axioms) (q : B.Axioms) :
    gap A ↔ gap B := by
  have mt : Measurable time := by unfold time; fun_prop
  exact exists_congr fun _ => and_congr_right fun _ => u.null p q (mt measurableSet_Ioc)

end
end WilsonPublicCheck.TokenWords

#print axioms WilsonPublicCheck.TokenWords.Fixed
#print axioms WilsonPublicCheck.TokenWords.shiftTest
#print axioms WilsonPublicCheck.TokenWords.shift_unique
#print axioms WilsonPublicCheck.TokenWords.shift_vector
#print axioms WilsonPublicCheck.TokenWords.Transports
#print axioms WilsonPublicCheck.TokenWords.Matches.transports
#print axioms WilsonPublicCheck.TokenWords.Transports.diagonal
#print axioms WilsonPublicCheck.TokenWords.Transports.project
#print axioms WilsonPublicCheck.TokenWords.Transports.null
#print axioms WilsonPublicCheck.TokenWords.levels
#print axioms WilsonPublicCheck.TokenWords.gap
#print axioms WilsonPublicCheck.TokenWords.Transports.levels_eq
#print axioms WilsonPublicCheck.TokenWords.Transports.gap_iff
