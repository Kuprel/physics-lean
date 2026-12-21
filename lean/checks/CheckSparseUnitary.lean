import checks.CheckSparsePhases
import checks.CheckTokenTranslations
import checks.CheckTokenFields

/-!
# The Hilbert spaces of corresponding Wilson phases

For aligned phase spaces, every corresponding pair of characters has
a unique unitary on microscopic words, including the vacuum. It transports
the common field domains, spacetime translations, all Borel spectral
projections and the full energy sets. The same linear identification
of labels works in every phase.
-/
namespace WilsonPublicCheck.Sparse
noncomputable section
set_option autoImplicit false
open YangMills Wilson Reconstruction Function Set MeasureTheory
open WilsonData (physicalLabel)

variable {g : GaugeGroup} {C : WilsonFamily g} {M : Maxwell.Reference g}
  {T U : Hierarchy C} {D : WilsonData M C}
  {A : Phases T} {B : Phases U} {e : T.Character ≃ₜ U.Character}

theorem label_surjective (p : T.Reconstructed) : Surjective (physicalLabel T) :=
  p.covers.comp p.represents

theorem label_adjoint (A : Phases T) (x : T.Character) (a : D.AdjointOn T)
    (v : C.Token) :
    physicalLabel T (D.starToken v) = (A.phaseTheory x).2.adjointLabel (physicalLabel T v) := by
  rw [(A.source x).commonAdjoint,a.respects]

theorem Aligned.cyclic (h : Aligned A B e) (x : T.Character) :
    TokenWords.Same (A.phaseTheory x).2 (B.phaseTheory (e x)).2
      (physicalLabel T) (physicalLabel U) :=
  fun _ v f => h.wightman x v f

abbrev Carries (A : Phases T) (B : Phases U) (x : T.Character) (y : U.Character) :=
  TokenWords.Matches (A.phaseTheory x).2 (B.phaseTheory y).2
    (physicalLabel T) (physicalLabel U)

theorem Aligned.unitary (h : Aligned A B e) (p : T.Reconstructed) (q : U.Reconstructed)
    (a : D.AdjointOn T) (b : D.AdjointOn U) (x : T.Character) :
    ∃! V, Carries A B x (e x) V :=
  (h.cyclic x).unitary (A.source x).axioms (B.source (e x)).axioms
    (label_surjective p) (label_surjective q) (label_adjoint A x a) (label_adjoint B (e x) b)

variable {x : T.Character} {y : U.Character}
  {V : (A.phaseTheory x).1.carrier ≃ₗᵢ[ℂ] (B.phaseTheory y).1.carrier}

theorem phase_fields (p : T.Reconstructed) (q : U.Reconstructed)
    (a : D.AdjointOn T) (b : D.AdjointOn U) (m : Carries A B x y V) :
    ∃! J, TokenWords.Fields (A.phaseTheory x).2 (B.phaseTheory y).2
      (physicalLabel T) (physicalLabel U) V J :=
  TokenWords.Matches.fields m (A.source x).axioms (B.source y).axioms
    (label_surjective p) (label_surjective q) (A.source x).faithful (B.source y).faithful
    (label_adjoint A x a) (label_adjoint B y b)

theorem phase_translations (p : T.Reconstructed) (m : Carries A B x y V) :
    TokenWords.Transports (A.phaseTheory x).2 (B.phaseTheory y).2 V :=
  TokenWords.Matches.transports m (A.source x).axioms (B.source y).axioms
    (A.source x).translations (B.source y).translations (label_surjective p)

theorem phase_projection (p : T.Reconstructed) (m : Carries A B x y V)
    {s : Set Spacetime} (l : MeasurableSet s) (v : (A.phaseTheory x).1.carrier) :
    V ((A.phaseTheory x).2.energyMomentum.projection s v) =
      (B.phaseTheory y).2.energyMomentum.projection s (V v) :=
  (phase_translations p m).project (A.source x).axioms (B.source y).axioms l v

theorem phase_spectrum (p : T.Reconstructed) (m : Carries A B x y V) :
    TokenWords.levels (A.phaseTheory x).2 = TokenWords.levels (B.phaseTheory y).2 ∧
    (TokenWords.gap (A.phaseTheory x).2 ↔ TokenWords.gap (B.phaseTheory y).2) :=
  ⟨(phase_translations p m).levels_eq (A.source x).axioms (B.source y).axioms,
    (phase_translations p m).gap_iff (A.source x).axioms (B.source y).axioms⟩

def SameLabels (T U : Hierarchy C) (J : T.labels.carrier ≃ₗ[ℂ] U.labels.carrier) :=
  ∀ v, J (physicalLabel T v) = physicalLabel U v

theorem SameLabels.unique (p : T.Reconstructed)
    {J K : T.labels.carrier ≃ₗ[ℂ] U.labels.carrier} (h : SameLabels T U J)
    (k : SameLabels T U K) : J = K := by
  apply LinearEquiv.ext
  intro l
  obtain ⟨i,rfl⟩ := label_surjective p l
  exact (h i).trans (k i).symm

theorem Aligned.common_labels (h : Aligned A B e) (p : T.Reconstructed)
    (q : U.Reconstructed) (a : D.AdjointOn T) (b : D.AdjointOn U) :
    ∃! J, SameLabels T U J ∧ ∀ x : T.Character, ∃! V,
      Carries A B x (e x) V ∧ TokenWords.Fields (A.phaseTheory x).2
        (B.phaseTheory (e x)).2 (physicalLabel T) (physicalLabel U) V J := by
  obtain ⟨V,m,_⟩ := h.unitary p q a b T.selected
  obtain ⟨J,k,_⟩ := phase_fields p q a b m
  have r : SameLabels T U J := k.tokens
  refine ⟨J,⟨r,fun x => ?_⟩,fun _ f => f.1.unique p r⟩
  obtain ⟨W,t,u⟩ := h.unitary p q a b x
  obtain ⟨K,l,_⟩ := phase_fields p q a b t
  have eq : J = K := r.unique p l.tokens
  refine ⟨W,⟨t,?_⟩,fun _ f => u _ f.1⟩
  exact eq.symm ▸ l

end
end WilsonPublicCheck.Sparse

#print axioms WilsonPublicCheck.Sparse.label_surjective
#print axioms WilsonPublicCheck.Sparse.label_adjoint
#print axioms WilsonPublicCheck.Sparse.Aligned.cyclic
#print axioms WilsonPublicCheck.Sparse.Carries
#print axioms WilsonPublicCheck.Sparse.Aligned.unitary
#print axioms WilsonPublicCheck.Sparse.phase_fields
#print axioms WilsonPublicCheck.Sparse.phase_translations
#print axioms WilsonPublicCheck.Sparse.phase_projection
#print axioms WilsonPublicCheck.Sparse.phase_spectrum
#print axioms WilsonPublicCheck.Sparse.SameLabels
#print axioms WilsonPublicCheck.Sparse.SameLabels.unique
#print axioms WilsonPublicCheck.Sparse.Aligned.common_labels
