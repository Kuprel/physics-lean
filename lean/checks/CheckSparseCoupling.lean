import checks.CheckSparseUnitary
import checks.CheckSparseInverse

/-!
# A Hilbert-space criterion that makes no initial phase selection

One may couple the two phase measures arbitrarily. A unitary on the
microscopic words is required only almost everywhere in this coupling.
Neither a measurable choice of unitaries nor a pointwise matching is
assumed. The coupling then has to be the graph measure of the unique
homeomorphism, and the word unitaries exist at every point.
-/
namespace WilsonPublicCheck.Sparse
noncomputable section
set_option autoImplicit false
open Theory YangMills Wilson Wilson.ObservablePhases Reconstruction Set MeasureTheory Filter

variable {g : GaugeGroup} {C : WilsonFamily g} {M : Maxwell.Reference g} {D : WilsonData M C}
  {T U : Hierarchy C} {A : Phases T} {B : Phases U} {e : T.Character ≃ₜ U.Character}
  {μ : Measure (T.Character × U.Character)}

structure Coupling (A : Phases T) (B : Phases U) (μ : Measure (T.Character × U.Character)) :
    Prop where
  first : μ.map Prod.fst = T.phaseMeasure
  second : μ.map Prod.snd = U.phaseMeasure
  match_word : ∀ᵐ z ∂μ, ∃ V, Carries A B z.1 z.2 V

def graphMeasure (e : T.Character ≃ₜ U.Character) :=
  T.phaseMeasure.map (fun x => (x,e x))

theorem Aligned.graph (h : Aligned A B e) (p : T.Reconstructed) (q : U.Reconstructed)
    (a : D.AdjointOn T) (b : D.AdjointOn U) :
    Coupling A B (graphMeasure e) := by
  have k : Measurable (fun x => (x,e x)) := measurable_id.prodMk e.continuous.measurable
  constructor
  · rw [graphMeasure,Measure.map_map measurable_fst k]
    exact Measure.map_id
  · rw [graphMeasure,Measure.map_map measurable_snd k]
    exact h.preserves.map_eq
  have r : ∀ᵐ z ∂graphMeasure e, e z.1 = z.2 := by
    apply (ae_map_iff k.aemeasurable (measurableSet_eq_fun
      (e.continuous.measurable.comp measurable_fst) measurable_snd)).mpr
    exact Eventually.of_forall fun _ => rfl
  filter_upwards [r] with z hz
  exact hz ▸ (h.unitary p q a b z.1).exists

theorem Coupling.signatures (m : Coupling A B μ) (p : T.Reconstructed) (q : U.Reconstructed) :
    ∀ᵐ z ∂μ, signature T z.1 = signature U z.2 := by
  filter_upwards [m.match_word] with z hz
  obtain ⟨_,k⟩ := hz
  exact products_to_words (A := A) (B := B) (TokenWords.Matches.same k) p q

theorem Coupling.average (m : Coupling A B μ) (p : T.Reconstructed) (q : U.Reconstructed)
    (w : SeparatedWord C) : read T none w.val = read U none w.val := by
  have r : (∫ z, signature T z.1 w ∂μ) = ∫ z, signature U z.2 w ∂μ :=
    integral_congr_ae ((m.signatures p q).mono fun _ h => congrFun h w)
  rw [← integral_map measurable_fst.aemeasurable (signature_continuous p w).aestronglyMeasurable,
    ← integral_map measurable_snd.aemeasurable (signature_continuous q w).aestronglyMeasurable,
    m.first,m.second] at r
  have a : (∫ x, signature T x w ∂T.phaseMeasure) = read T none w.val :=
    p.mixture _ _ (separated_list w.property)
  have b : (∫ x, signature U x w ∂U.phaseMeasure) = read U none w.val :=
    q.mixture _ _ (separated_list w.property)
  exact a.symm.trans (r.trans b)

theorem Coupling.align (m : Coupling A B μ) (p : T.Reconstructed) (q : U.Reconstructed)
    (u : Law D T) (v : Law D U) :
    ∃! e, Aligned A B e :=
  identify A B SparseTube.offset_grid dense_univ p q u v (fun w => m.average p q w.val)

theorem Coupling.determined (m : Coupling A B μ) (p : T.Reconstructed) (q : U.Reconstructed)
    (v : Law D U) (h : Aligned A B e) : μ = graphMeasure e := by
  have k : Measurable (fun x => (x,e x)) := measurable_id.prodMk e.continuous.measurable
  rw [graphMeasure,← m.first,Measure.map_map k measurable_fst]
  calc
    μ = μ.map id := (Measure.map_id).symm
    _ = _ := Measure.map_congr (by
      filter_upwards [m.signatures p q] with z hz
      exact Prod.ext rfl (v.separates (hz.symm.trans (h.words z.1))))

theorem coupling_iff (A : Phases T) (B : Phases U) (p : T.Reconstructed) (q : U.Reconstructed)
    (a : D.AdjointOn T) (b : D.AdjointOn U) (u : Law D T) (v : Law D U) :
    (∃ μ, Coupling A B μ) ↔ (∃! e, Aligned A B e) := by
  constructor
  · rintro ⟨μ,m⟩
    exact m.align p q u v
  rintro ⟨e,h,_⟩
  exact ⟨_,h.graph p q a b⟩

theorem coupling_unique (m : Coupling A B μ) (p : T.Reconstructed) (q : U.Reconstructed)
    (u : Law D T) (v : Law D U) {ν : Measure (T.Character × U.Character)} (n : Coupling A B ν) :
    μ = ν := by
  obtain ⟨e,h,_⟩ := m.align p q u v
  exact (m.determined p q v h).trans (n.determined p q v h).symm

end
end WilsonPublicCheck.Sparse

#print axioms WilsonPublicCheck.Sparse.Coupling
#print axioms WilsonPublicCheck.Sparse.graphMeasure
#print axioms WilsonPublicCheck.Sparse.Aligned.graph
#print axioms WilsonPublicCheck.Sparse.Coupling.signatures
#print axioms WilsonPublicCheck.Sparse.Coupling.average
#print axioms WilsonPublicCheck.Sparse.Coupling.align
#print axioms WilsonPublicCheck.Sparse.Coupling.determined
#print axioms WilsonPublicCheck.Sparse.coupling_iff
#print axioms WilsonPublicCheck.Sparse.coupling_unique
