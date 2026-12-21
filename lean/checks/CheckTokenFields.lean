import checks.CheckTokenWords
import math.CyclicLabels

/-!
# Intertwining the Wightman fields on their common domains

The Hilbert-space identification restricts to the physical domains.
Faithfulness turns this restriction into a linear equivalence of
labels. The proof does not require bounded field operators.
-/
namespace WilsonPublicCheck.TokenWords
noncomputable section
set_option autoImplicit false
open Theory Set Function YangMills

variable {I : Type} {H K : HilbertSpace} {L R : FieldLabels}
  {A : WightmanTheory H L} {B : WightmanTheory K R}
  {a : I → L.carrier} {b : I → R.carrier} {V : H.carrier ≃ₗᵢ[ℂ] K.carrier}

structure Fields (A : WightmanTheory H L) (B : WightmanTheory K R) (a : I → L.carrier)
    (b : I → R.carrier) (V : H.carrier ≃ₗᵢ[ℂ] K.carrier) (J : L.carrier ≃ₗ[ℂ] R.carrier) :
    Prop where
  tokens : ∀ i, J (a i) = b i
  adjoints : ∀ l, J (A.adjointLabel l) = B.adjointLabel (J l)
  common : ∃ W : A.fields.domain ≃ₗ[ℂ] B.fields.domain,
    (∀ x, (W x).val = V x.val) ∧ ∀ l f x, W (A.fields.field l f x) = B.fields.field (J l) f (W x)

theorem Matches.fields (m : Matches A B a b V) (p : A.Axioms) (q : B.Axioms)
    (s : Surjective a) (t : Surjective b)
    (k : A.fields.Faithful) (l : B.fields.Faithful) {starToken : I → I}
    (r : ∀ i, a (starToken i) = A.adjointLabel (a i))
    (u : ∀ i, b (starToken i) = B.adjointLabel (b i)) :
    ∃! J, Fields A B a b V J := by
  have d := presents A a p s
  have e := presents B b q t
  let W := CyclicDomain.restrict d e (V := V) m
  have h (i : I) (f : YangMills.TestFunction) (x : A.fields.domain) :
      W (A.fields.field (a i) f x) = B.fields.field (b i) f (W x) :=
    CyclicDomain.on_domain d e m _ _ (fun w => m ((i,f)::w)) x
  obtain ⟨J,⟨g,c⟩,_⟩ := CyclicLabels.smeared s t (A := A.fields.field) (B := B.fields.field)
    k l W h
  refine ⟨J,⟨g,?_,W,fun _ => rfl,c⟩,?_⟩
  · intro v
    obtain ⟨i,rfl⟩ := s v
    rw [← r,g,g,u]
  intro J' h'
  apply LinearEquiv.ext
  intro v
  obtain ⟨i,rfl⟩ := s v
  rw [h'.tokens,g]

theorem Fields.domain {J : L.carrier ≃ₗ[ℂ] R.carrier}
    (h : Fields A B a b V J) (x : H.carrier) :
    x ∈ A.fields.domain ↔ V x ∈ B.fields.domain := by
  obtain ⟨W,c,_⟩ := h.common
  constructor
  · intro k
    exact (c ⟨x,k⟩) ▸ (W ⟨x,k⟩).property
  intro k
  obtain ⟨u,e⟩ := W.surjective ⟨V x,k⟩
  have z : V u.val = V x := (c u).symm.trans (congrArg Subtype.val e)
  exact V.injective z ▸ u.property

theorem Fields.graph {J : L.carrier ≃ₗ[ℂ] R.carrier}
    (h : Fields A B a b V J) (l : L.carrier) (f : YangMills.TestFunction)
    (x y : H.carrier) :
    (∃ z : A.fields.domain, z.val = x ∧ (A.fields.field l f z).val = y) ↔
      ∃ z : B.fields.domain, z.val = V x ∧ (B.fields.field (J l) f z).val = V y := by
  obtain ⟨W,c,d⟩ := h.common
  constructor
  · rintro ⟨z,rfl,rfl⟩
    exact ⟨W z,c _,by rw [← d,c]⟩
  rintro ⟨w,hx,hy⟩
  obtain ⟨z,rfl⟩ := W.surjective w
  exact ⟨z,V.injective ((c _).symm.trans hx),V.injective (by rw [← c,d,hy])⟩

end
end WilsonPublicCheck.TokenWords

#print axioms WilsonPublicCheck.TokenWords.Fields
#print axioms WilsonPublicCheck.TokenWords.Matches.fields
#print axioms WilsonPublicCheck.TokenWords.Fields.domain
#print axioms WilsonPublicCheck.TokenWords.Fields.graph
