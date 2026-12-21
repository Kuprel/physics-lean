import checks.CheckSparseUnitary

/-!
# Fixed raw coordinates in every engineering grade

Matching the microscopic tokens identifies the full grade-by-grade
quotients. In particular their dimensions, null relations and the
physical unit agree, even when the initial quotient maps differ.
-/
namespace WilsonPublicCheck.Sparse
noncomputable section
set_option autoImplicit false
open Theory YangMills Wilson Reconstruction Function
open WilsonData (physicalLabel)

variable {g : GaugeGroup} {C : WilsonFamily g} {M : Maxwell.Reference g} {D : WilsonData M C}
  {T U : Hierarchy C} {J : T.labels.carrier ≃ₗ[ℂ] U.labels.carrier}
  (a : D.AdjointOn T) (b : D.AdjointOn U)

def quotient (d : ℕ) : RawSpace (D.raw.width d) →ₗ[ℂ] T.Field d := (a.quotient d).choose

theorem projected (d : ℕ) (v : RawSpace (D.raw.width d)) :
    T.project (D.raw.token ⟨d,v⟩) = ⟨d,quotient a d v⟩ :=
  (a.quotient d).choose_spec v

theorem quotient_onto (d : ℕ) : Surjective (quotient a d) := by
  intro l
  obtain ⟨j,h⟩ := a.covers ⟨d,l⟩
  obtain ⟨⟨k,v⟩,rfl⟩ := D.raw.onto j
  rw [projected a] at h
  have e : k = d := congrArg Sigma.fst h
  subst k
  exact ⟨v,eq_of_heq (Sigma.mk.inj h).2⟩

theorem quotient_unit : quotient a 4 D.raw.unit = T.unitAtFour :=
  eq_of_heq (Sigma.mk.inj ((projected a 4 D.raw.unit).symm.trans a.unitProjects)).2

theorem SameLabels.graded (p : T.Reconstructed) (q : U.Reconstructed)
    (h : SameLabels T U J) (d : ℕ) :
    ∃! G : T.Field d ≃ₗ[ℂ] U.Field d, ∀ v, G (quotient a d v) = quotient b d v := by
  refine CyclicLabels.identify (quotient_onto a d) (quotient_onto b d)
    (P := J.toLinearMap.comp (T.toLabel d)) (J.injective.comp (p.injective d))
    (q.injective d) ?_
  intro v
  have e := h (D.raw.token ⟨d,v⟩)
  rw [physicalLabel,projected a,physicalLabel,projected b] at e
  exact e

theorem SameLabels.relations (p : T.Reconstructed) (q : U.Reconstructed)
    (h : SameLabels T U J) (d : ℕ) :
    LinearMap.ker (quotient a d) = LinearMap.ker (quotient b d) ∧
      Module.finrank ℂ (T.Field d) = Module.finrank ℂ (U.Field d) := by
  obtain ⟨G,e,_⟩ := h.graded a b p q d
  refine ⟨?_,G.finrank_eq⟩
  ext v
  rw [LinearMap.mem_ker,LinearMap.mem_ker,← e,map_eq_zero_iff G G.injective]

theorem SameLabels.unit (a : D.AdjointOn T) (b : D.AdjointOn U)
    (h : SameLabels T U J) :
    J (T.toLabel 4 T.unitAtFour) = U.toLabel 4 U.unitAtFour := by
  have e := h (D.raw.token ⟨4,D.raw.unit⟩)
  rw [physicalLabel,a.unitProjects,physicalLabel,b.unitProjects] at e
  exact e

theorem SameLabels.respects (p : T.Reconstructed) (a : D.AdjointOn T) (b : D.AdjointOn U)
    (h : SameLabels T U J) (l : T.labels.carrier) :
    J (T.theory.adjointLabel l) = U.theory.adjointLabel (J l) := by
  obtain ⟨i,rfl⟩ := label_surjective p l
  rw [← a.respects,h (D.starToken i),h i,b.respects]

end
end WilsonPublicCheck.Sparse

#print axioms WilsonPublicCheck.Sparse.quotient
#print axioms WilsonPublicCheck.Sparse.projected
#print axioms WilsonPublicCheck.Sparse.quotient_onto
#print axioms WilsonPublicCheck.Sparse.quotient_unit
#print axioms WilsonPublicCheck.Sparse.SameLabels.graded
#print axioms WilsonPublicCheck.Sparse.SameLabels.relations
#print axioms WilsonPublicCheck.Sparse.SameLabels.unit
#print axioms WilsonPublicCheck.Sparse.SameLabels.respects
