import checks.CheckSparseVolume
import checks.CheckSparseSelection
import checks.CheckSparseCoupling
import checks.CheckSparsePurity

/-!
# Infinite volume, unitaries and the choice of vacuum

U25 can be formulated as the existence of a coupling allowing transport
of the microscopic field words almost everywhere. For a convergent
matched run, a single factorizing refinement suffices to transport
the selected Hamiltonian to every refinement of that run.
-/
namespace WilsonPublicCheck.Sparse
noncomputable section
set_option autoImplicit false
open Theory YangMills Wilson Reconstruction MeasureTheory Set VolumeSelection

variable {G : Volume.Group} (r : Volume.Run G)

def coupled (p q : Schedule) : Prop :=
  ∀ (A : Phases (system r p)) (B : Phases (system r q)), ∃ μ, Coupling A B μ

theorem coupled_iff (p q : Schedule) : coupled r p q ↔ equivalent r p q := by
  have a := (r.2.refinement p.val p.property).continuum
  have b := (r.2.refinement q.val q.property).continuum
  exact forall_congr' fun A => forall_congr' fun B => coupling_iff A B
    a.reconstruction b.reconstruction a.adjoints b.adjoints a.phaseCorrelations b.phaseCorrelations

theorem run_criterion : settles r ↔ ∀ p q, coupled r p q := by
  constructor
  · intro h p q
    exact (coupled_iff r p q).mpr (stable_equivalence r SparseTube.offset_grid dense_univ
      ((sparse_criterion r SparseTube.offset_grid dense_univ).mp h) p q)
  intro h
  exact suffices_interlaced r 0 fun p q _ => (coupled_iff r p q).mp (h p q)

theorem unitary_criterion :
    Volume.UniqueVolumes ↔ ∀ G : Volume.Group, Nonempty (Volume.Run G) ∧
      ∀ r : Volume.Run G, ∀ p q, coupled r p q :=
  forall_congr' fun _ => and_congr_right fun _ => forall_congr' run_criterion

theorem common_quotients (h : settles r) (p q : Schedule) :
    let a := (r.2.refinement p.val p.property).continuum
    let b := (r.2.refinement q.val q.property).continuum
    ∀ d, LinearMap.ker (quotient a.adjoints d) = LinearMap.ker (quotient b.adjoints d) ∧
      Module.finrank ℂ ((system r p).Field d) = Module.finrank ℂ ((system r q).Field d) := by
  intro a b d
  obtain ⟨A⟩ := a.vacuumSectors
  obtain ⟨B⟩ := b.vacuumSectors
  obtain ⟨e,k,_⟩ := (coupled_iff r p q).mp ((run_criterion r).mp h p q) A B
  obtain ⟨J,⟨j,_⟩,_⟩ := k.common_labels a.reconstruction b.reconstruction a.adjoints b.adjoints
  exact j.relations a.adjoints b.adjoints a.reconstruction b.reconstruction d

theorem transports_selected (h : settles r) {S : Set Space} (s : Dense S) (p : Schedule)
    (f : factorizes r.2.lattice (system r p) SparseTube.offset S) (q : Schedule) :
    ∃! V, Selected (system r p) (system r q) V ∧
      HamiltonianDictionary.Conjugates (hamiltonian (system r p)) (hamiltonian (system r q)) V ∧
      operatorEnergies (system r p) = operatorEnergies (system r q) ∧
      ((spectrum (system r p)).Gap ↔ (spectrum (system r q)).Gap) := by
  have a := (r.2.refinement p.val p.property).continuum
  have b := (r.2.refinement q.val q.property).continuum
  obtain ⟨A⟩ := a.vacuumSectors
  obtain ⟨B⟩ := b.vacuumSectors
  obtain ⟨e,k,_⟩ := (coupled_iff r p q).mp ((run_criterion r).mp h p q) A B
  have c := (factorization_iff A SparseTube.offset_grid s a.reconstruction a.adjoints
    a.fieldSpace a.phaseCorrelations).mp f
  exact k.chosen a.reconstruction b.reconstruction a.adjoints b.adjoints b.phaseCorrelations
    (by rw [c.elim (system r p).selected (e.symm (system r q).selected),e.apply_symm_apply])

end
end WilsonPublicCheck.Sparse

#print axioms WilsonPublicCheck.Sparse.coupled
#print axioms WilsonPublicCheck.Sparse.coupled_iff
#print axioms WilsonPublicCheck.Sparse.run_criterion
#print axioms WilsonPublicCheck.Sparse.unitary_criterion
#print axioms WilsonPublicCheck.Sparse.common_quotients
#print axioms WilsonPublicCheck.Sparse.transports_selected
