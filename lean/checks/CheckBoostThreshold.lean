import checks.CheckBoostEnergies

/-!
# The exact shape of the positive energy spectrum

Every matched Hamiltonian has a finite nonnegative threshold. The
spectrum above it is a full ray, even when the threshold vanishes.
-/
namespace WilsonPublicCheck.Motion
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

def threshold := sInf (M.spectrum ∩ Ioi 0)

theorem nonempty : (M.spectrum ∩ Ioi 0).Nonempty := by
  obtain ⟨_,_,_,_,_,_,_,u,p,q⟩ := M.properties
  exact ⟨u,p,q⟩

theorem lower : BddBelow (M.spectrum ∩ Ioi 0) :=
  ⟨0,fun _ e => le_of_lt e.2⟩

theorem threshold_nonneg : 0 ≤ threshold M :=
  le_csInf (nonempty M) fun _ e => le_of_lt e.2

theorem threshold_mem : threshold M ∈ M.spectrum := by
  have c : IsClosed M.spectrum := by
    rw [MatchedModel.spectrum,generator_spectrum M.properties.1]
    exact energies_closed _
  exact closure_minimal inter_subset_left c (csInf_mem_closure (nonempty M) (lower M))

theorem threshold_le {u : ℝ} (e : u ∈ M.spectrum) (p : 0 < u) : threshold M ≤ u :=
  csInf_le (lower M) ⟨e,p⟩

theorem ray : M.spectrum = insert 0 (Ici (threshold M)) := by
  obtain ⟨_,_,_,_,_,z,p,_⟩ := M.properties
  ext u
  constructor
  · intro e
    exact (p e : 0 ≤ u).eq_or_lt.imp Eq.symm (fun k => threshold_le M e k)
  rintro (rfl|l)
  · exact z
  rcases (show threshold M ≤ u from l).eq_or_lt with rfl|r
  · exact threshold_mem M
  obtain ⟨y,k,v⟩ := exists_lt_of_csInf_lt (nonempty M) r
  exact above M.properties.1 k.1 k.2 v.le

theorem gap_iff {m : ℝ} :
    Disjoint M.spectrum (Ioo 0 m) ↔ m ≤ threshold M := by
  refine ⟨fun d => le_csInf (nonempty M) (fun x k => le_of_not_gt fun e =>
    Set.disjoint_left.mp d k.1 ⟨k.2,e⟩),fun u => Set.disjoint_left.mpr ?_⟩
  intro x k f
  exact f.2.not_ge (u.trans (threshold_le M k f.1))

theorem least_iff {m : ℝ} :
    IsLeast (M.spectrum ∩ Ioi 0) m ↔ 0 < m ∧ m = threshold M := by
  refine ⟨fun a => ⟨a.1.2,le_antisymm (le_csInf (nonempty M) a.2)
    (threshold_le M a.1.1 a.1.2)⟩,?_⟩
  rintro ⟨p,rfl⟩
  exact ⟨⟨threshold_mem M,p⟩,fun _ k => threshold_le M k.1 k.2⟩

end
end WilsonPublicCheck.Motion

#print axioms WilsonPublicCheck.Motion.threshold
#print axioms WilsonPublicCheck.Motion.nonempty
#print axioms WilsonPublicCheck.Motion.lower
#print axioms WilsonPublicCheck.Motion.threshold_nonneg
#print axioms WilsonPublicCheck.Motion.threshold_mem
#print axioms WilsonPublicCheck.Motion.threshold_le
#print axioms WilsonPublicCheck.Motion.ray
#print axioms WilsonPublicCheck.Motion.gap_iff
#print axioms WilsonPublicCheck.Motion.least_iff
