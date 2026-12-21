import CheckPhases
import math.CyclicDomain

/-!
# Wightman words in common microscopic coordinates

The hierarchy and the Hilbert space can differ on the two sides.
The adjoint of a letter is represented by the same microscopic token
in the two theories. Lifting whole words to those coordinates makes
the Gram equality applicable before any comparison of the physical
field spaces.
-/
namespace WilsonPublicCheck.TokenWords
noncomputable section
set_option autoImplicit false
open Theory Set YangMills Function
open scoped InnerProductSpace

abbrev Word (I : Type) := List (I × YangMills.TestFunction)

variable {I : Type} {H K : HilbertSpace} {L R : FieldLabels}
  (A : WightmanTheory H L) (B : WightmanTheory K R)
  (a : I → L.carrier) (b : I → R.carrier)

def interpret (w : Word I) : FieldWord L := w.map fun p => (a p.1,p.2)

def vector (w : Word I) : A.fields.domain := A.fields.vector (interpret a w)

theorem lift_word (s : Surjective a) : Surjective (interpret a) := by
  intro w
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons l w ih =>
    obtain ⟨v,rfl⟩ := ih
    obtain ⟨l,f⟩ := l
    obtain ⟨i,rfl⟩ := s l
    exact ⟨(i,f)::v,rfl⟩

theorem presents (p : A.Axioms) (s : Surjective a) :
    CyclicDomain.Presents A.fields.domain (vector A a) := by
  refine ⟨p.w1.domain.denseDomain,?_⟩
  have g : Set.range (fun w => (vector A a w).val) =
      Set.range (fun v => (A.fields.vector v).val) := by
    ext x
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨interpret a w,rfl⟩
    rintro ⟨v,rfl⟩
    obtain ⟨w,rfl⟩ := lift_word a s v
    exact ⟨w,rfl⟩
  rw [g]
  exact p.w1.domain.cyclicVacuum.symm

def reverse (starToken : I → I) (w : Word I) : Word I :=
  w.reverse.map fun p => (starToken p.1,conjugateTest p.2)

theorem reverse_interpret {starToken : I → I}
    (h : ∀ i, a (starToken i) = A.adjointLabel (a i)) (w : Word I) :
    interpret a (reverse starToken w) = adjointWord A (interpret a w) := by
  simp [interpret,reverse,adjointWord,List.map_reverse,Function.comp_def,h]

def Same : Prop :=
  ∀ (n : ℕ) (v : Fin n → I) (f : Fin n → YangMills.TestFunction),
    A.fields.vacuumExpectation (a ∘ v) f = B.fields.vacuumExpectation (b ∘ v) f

variable {A B a b}

theorem expand (a : I → L.carrier) (w : Word I) :
    List.ofFn (fun i => (a (w.get i).1,(w.get i).2)) = interpret a w := by
  conv_rhs => rw [interpret,← List.ofFn_get w,List.map_ofFn]
  rfl

theorem Same.word (h : Same A B a b) (w : Word I) :
    expectation A (interpret a w) = expectation B (interpret b w) := by
  have r := h w.length (fun i => (w.get i).1) (fun i => (w.get i).2)
  simpa only [FieldSystem.vacuumExpectation,Function.comp_apply,expectation,
    expand] using r

theorem Same.gram (h : Same A B a b) (p : A.Axioms) (q : B.Axioms) {starToken : I → I}
    (r : ∀ i, a (starToken i) = A.adjointLabel (a i))
    (s : ∀ i, b (starToken i) = B.adjointLabel (b i)) (v w : Word I) :
    ⟪(vector A a v).val,(vector A a w).val⟫_ℂ =
      ⟪(vector B b v).val,(vector B b w).val⟫_ℂ := by
  unfold vector
  rw [adjointWord_eq p,adjointWord_eq q,← reverse_interpret A a r,← reverse_interpret B b s]
  simpa only [interpret,List.map_append] using h.word (reverse starToken v ++ w)

def Matches (A : WightmanTheory H L) (B : WightmanTheory K R)
    (a : I → L.carrier) (b : I → R.carrier) (V : H.carrier ≃ₗᵢ[ℂ] K.carrier) : Prop :=
  ∀ w, V (vector A a w).val = (vector B b w).val

theorem Same.unitary (h : Same A B a b) (p : A.Axioms) (q : B.Axioms)
    (u : Surjective a) (t : Surjective b) {starToken : I → I}
    (r : ∀ i, a (starToken i) = A.adjointLabel (a i))
    (s : ∀ i, b (starToken i) = B.adjointLabel (b i)) :
    ∃! V, Matches A B a b V :=
  CyclicDomain.unitary (presents A a p u) (presents B b q t) (h.gram p q r s)

variable {V : H.carrier ≃ₗᵢ[ℂ] K.carrier}

theorem Matches.vacuum (m : Matches A B a b V) :
    V A.fields.vacuum.val = B.fields.vacuum.val := m []

theorem Matches.same (m : Matches A B a b V) : Same A B a b := by
  intro n v f
  have r := m (List.ofFn fun i => (v i,f i))
  simp only [vector,interpret,List.map_ofFn,Function.comp_def] at r
  rw [FieldSystem.vacuumExpectation,FieldSystem.vacuumExpectation,
    ← V.inner_map_map,m.vacuum]
  exact congrArg (fun y => ⟪B.fields.vacuum.val,y⟫_ℂ) r

end
end WilsonPublicCheck.TokenWords

#print axioms WilsonPublicCheck.TokenWords.Word
#print axioms WilsonPublicCheck.TokenWords.interpret
#print axioms WilsonPublicCheck.TokenWords.vector
#print axioms WilsonPublicCheck.TokenWords.lift_word
#print axioms WilsonPublicCheck.TokenWords.presents
#print axioms WilsonPublicCheck.TokenWords.reverse
#print axioms WilsonPublicCheck.TokenWords.reverse_interpret
#print axioms WilsonPublicCheck.TokenWords.Same
#print axioms WilsonPublicCheck.TokenWords.expand
#print axioms WilsonPublicCheck.TokenWords.Same.word
#print axioms WilsonPublicCheck.TokenWords.Same.gram
#print axioms WilsonPublicCheck.TokenWords.Matches
#print axioms WilsonPublicCheck.TokenWords.Same.unitary
#print axioms WilsonPublicCheck.TokenWords.Matches.vacuum
#print axioms WilsonPublicCheck.TokenWords.Matches.same
