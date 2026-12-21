import checks.CheckSparseInverse
import checks.CheckSparseUnitary
import CheckReplicas
import math.HamiltonianDictionary

/-!
# When the chosen Wilson vacua correspond

Coincidence of the selected characters is equivalent to transport of
their microscopic words. Under this precise condition the unitary
conjugates the full unbounded Hamiltonians, and the positive gap
condition transfers in both directions.
-/
namespace WilsonPublicCheck.Sparse
noncomputable section
set_option autoImplicit false
open Theory YangMills Wilson Reconstruction Wilson.ObservablePhases
open WilsonData (physicalLabel)

variable {g : GaugeGroup} {C : WilsonFamily g} {M : Maxwell.Reference g}
  {T U : Hierarchy C} {D : WilsonData M C}
  {A : Phases T} {B : Phases U} {e : T.Character ≃ₜ U.Character}

abbrev Selected (T U : Hierarchy C) :=
  TokenWords.Matches T.theory U.theory (physicalLabel T) (physicalLabel U)

theorem same_selected (A : Phases T) (B : Phases U) :
    agreesOnProducts A T.selected B U.selected ↔
      TokenWords.Same T.theory U.theory (physicalLabel T) (physicalLabel U) := by
  rw [agreesOnProducts,A.selectedTheory,B.selectedTheory]

theorem Aligned.selected_iff (h : Aligned A B e) (p : T.Reconstructed) (q : U.Reconstructed)
    (a : D.AdjointOn T) (b : D.AdjointOn U) (l : Law D U) :
    e T.selected = U.selected ↔ ∃! V, Selected T U V := by
  rw [← l.separates.eq_iff,← h.words,← products_iff_words (A := A) (B := B) p q,
    same_selected]
  refine ⟨fun k => k.unitary p.axioms q.axioms (label_surjective p) (label_surjective q)
    a.respects b.respects,?_⟩
  rintro ⟨V,m,_⟩
  exact TokenWords.Matches.same m

variable {V : T.H.carrier ≃ₗᵢ[ℂ] U.H.carrier}

theorem selected_transports (A : Phases T) (B : Phases U)
    (p : T.Reconstructed) (q : U.Reconstructed) (m : Selected T U V) :
    TokenWords.Transports T.theory U.theory V :=
  TokenWords.Matches.transports m p.axioms q.axioms
    (translations_selected A) (translations_selected B) (label_surjective p)

theorem chosen_hamiltonian (A : Phases T) (B : Phases U)
    (p : T.Reconstructed) (q : U.Reconstructed) (m : Selected T U V) :
    HamiltonianDictionary.Conjugates (hamiltonian T) (hamiltonian U) V :=
  HamiltonianDictionary.transport (F := clockFlow T) (G := clockFlow U)
    fun t x => selected_transports A B p q m (WilsonTime.along (-t)) x

theorem chosen_spectrum (A : Phases T) (B : Phases U)
    (p : T.Reconstructed) (q : U.Reconstructed) (m : Selected T U V) :
    operatorEnergies T = operatorEnergies U ∧ ((spectrum T).Gap ↔ (spectrum U).Gap) := by
  have u := selected_transports A B p q m
  rw [generator_spectrum p,generator_spectrum q]
  exact ⟨u.levels_eq p.axioms q.axioms,u.gap_iff p.axioms q.axioms⟩

theorem Aligned.chosen (h : Aligned A B e) (p : T.Reconstructed) (q : U.Reconstructed)
    (a : D.AdjointOn T) (b : D.AdjointOn U) (l : Law D U) (k : e T.selected = U.selected) :
    ∃! V, Selected T U V ∧ HamiltonianDictionary.Conjugates (hamiltonian T) (hamiltonian U) V ∧
      operatorEnergies T = operatorEnergies U ∧ ((spectrum T).Gap ↔ (spectrum U).Gap) := by
  obtain ⟨V,m,d⟩ := (h.selected_iff p q a b l).mp k
  exact ⟨V,⟨m,chosen_hamiltonian A B p q m,chosen_spectrum A B p q m⟩,fun _ v => d _ v.1⟩

end
end WilsonPublicCheck.Sparse

#print axioms WilsonPublicCheck.Sparse.Selected
#print axioms WilsonPublicCheck.Sparse.same_selected
#print axioms WilsonPublicCheck.Sparse.Aligned.selected_iff
#print axioms WilsonPublicCheck.Sparse.selected_transports
#print axioms WilsonPublicCheck.Sparse.chosen_hamiltonian
#print axioms WilsonPublicCheck.Sparse.chosen_spectrum
#print axioms WilsonPublicCheck.Sparse.Aligned.chosen
