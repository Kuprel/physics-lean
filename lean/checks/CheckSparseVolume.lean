import checks.CheckSparseBasis
import checks.CheckWilsonVolume

/-!
# U25 reduced to countably many period sequences per matched run

Times are integers plus or minus 1/(4k+4), sites are uniformly
separated in time, space coordinates are in a fixed countable
dense set, and labels are individual raw coordinate vectors. The
remaining convergence problem concerns actual period tables.
-/
namespace WilsonPublicCheck.Sparse
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology YangMills Wilson Wilson.ObservablePhases
open scoped Classical

open VolumeSelection Reconstruction
variable {G : Volume.Group} (r : Volume.Run G) {δ : ℕ → ℝ} {S : Set Space}

abbrev system (p : Schedule) := (r.1.refine p.val p.property).hierarchy

abbrev samples (δ : ℕ → ℝ) (S : Set Space) := Sample r.2.lattice δ S

def tests (w : samples r δ S) : Volume.Test G r :=
  ⟨w.1,token r.2.lattice ∘ w.2.1,⟨w.2.2.val,separated w.2.2⟩⟩

def sequence (w : samples r δ S) : ℕ → ℂ := Volume.read G r (tests r w)

def stable (δ : ℕ → ℝ) (S : Set Space) : Prop :=
  ∀ w : samples r δ S, ∃ z, Tendsto (sequence r w) atTop (𝓝 z)

def settles : Prop := ∀ v : Volume.Test G r, ∃ z, Tendsto (Volume.read G r v) atTop (𝓝 z)

theorem extract (v : Volume.Test G r) :
    extracts (Volume.read G r v) (fun p => Volume.selected r v.2.1 p v.2.2) :=
  (Volume.selection r v.2.1).pointwise v.2.2

theorem sparse_agree (h : stable r δ S) (p q : Schedule) :
    Agree δ S (system r p) (system r q) := by
  have a := (r.2.refinement p.val p.property).continuum
  have b := (r.2.refinement q.val q.property).continuum
  refine from_samples r.2.lattice a.adjoints b.adjoints a.fieldSpace b.fieldSpace ?_
  intro w
  obtain ⟨z,hz⟩ := h w
  have k := extract r (tests r w)
  exact (identifies k p (hz.comp p.property.tendsto_atTop)).trans
    (identifies k q (hz.comp q.property.tendsto_atTop)).symm

def equivalent (p q : Schedule) :=
  ∀ (A : Phases (system r p)) (B : Phases (system r q)),
    ∃! e : (system r p).Character ≃ₜ (system r q).Character, Aligned A B e

theorem stable_equivalence (a : SparseTube.Sampling δ) (d : Dense S) (h : stable r δ S)
    (p q : Schedule) : equivalent r p q := by
  have s := (r.2.refinement p.val p.property).continuum
  have t := (r.2.refinement q.val q.property).continuum
  exact fun A B => identify A B a d s.reconstruction t.reconstruction
    s.phaseCorrelations t.phaseCorrelations (sparse_agree r h p q)

theorem equivalent_selected {p q : Schedule} (h : equivalent r p q) (v : Volume.Test G r) :
    Volume.selected r v.2.1 p v.2.2 = Volume.selected r v.2.1 q v.2.2 := by
  have a := (r.2.refinement p.val p.property).continuum
  have b := (r.2.refinement q.val q.property).continuum
  obtain ⟨A⟩ := a.vacuumSectors
  obtain ⟨B⟩ := b.vacuumSectors
  obtain ⟨_,e,_⟩ := h A B
  exact e.average a.reconstruction b.reconstruction v.2.1 v.2.2.property

theorem suffices_interlaced (gap : ℕ → ℕ)
    (h : ∀ p q, apart gap p q → equivalent r p q) : settles r := by
  intro v
  exact (criterion (extract r v) gap).mpr fun p q k => equivalent_selected r (h p q k) v

theorem sparse_criterion (a : SparseTube.Sampling δ) (d : Dense S) :
    settles r ↔ stable r δ S := by
  constructor
  · exact fun h w => h (tests r w)
  intro h
  exact suffices_interlaced r 0 fun p q _ => stable_equivalence r a d h p q

theorem phase_criterion (gap : ℕ → ℕ) :
    settles r ↔ ∀ p q, apart gap p q → equivalent r p q := by
  refine ⟨fun h p q _ => ?_,suffices_interlaced r gap⟩
  exact stable_equivalence r SparseTube.offset_grid dense_univ
    ((sparse_criterion r SparseTube.offset_grid dense_univ).mp h) p q

theorem sparse_failure (a : SparseTube.Sampling δ) (d : Dense S) (h : ¬ settles r) :
    ∃ w : samples r δ S, ∃ p q : Schedule, ∃ x y, x ≠ y ∧
      Tendsto (sequence r w ∘ p.val) atTop (𝓝 x) ∧
      Tendsto (sequence r w ∘ q.val) atTop (𝓝 y) := by
  have k := mt (sparse_criterion r a d).mpr h
  obtain ⟨w,hw⟩ := not_forall.mp k
  exact ⟨w,two_limits (extract r (tests r w)) hw⟩

theorem countable_criterion :
    ∃ S : Set Space, S.Countable ∧ Dense S ∧
      (∀ G : Volume.Group, ∀ r : Volume.Run G, Countable (samples r SparseTube.offset S)) ∧
      (Volume.UniqueVolumes ↔ ∀ G : Volume.Group, Nonempty (Volume.Run G) ∧
        ∀ r : Volume.Run G, stable r SparseTube.offset S) := by
  obtain ⟨S,c,d⟩ := TopologicalSpace.exists_countable_dense Space
  refine ⟨S,c,d,fun _ r => count_samples _ _ c,?_⟩
  exact ⟨fun h G => ⟨(h G).1,fun r => (sparse_criterion r SparseTube.offset_grid d).mp
      ((h G).2 r)⟩,fun h G => ⟨(h G).1,fun r => (sparse_criterion r SparseTube.offset_grid d).mpr
      ((h G).2 r)⟩⟩

end
end WilsonPublicCheck.Sparse

#print axioms WilsonPublicCheck.Sparse.system
#print axioms WilsonPublicCheck.Sparse.samples
#print axioms WilsonPublicCheck.Sparse.tests
#print axioms WilsonPublicCheck.Sparse.sequence
#print axioms WilsonPublicCheck.Sparse.stable
#print axioms WilsonPublicCheck.Sparse.settles
#print axioms WilsonPublicCheck.Sparse.extract
#print axioms WilsonPublicCheck.Sparse.sparse_agree
#print axioms WilsonPublicCheck.Sparse.equivalent
#print axioms WilsonPublicCheck.Sparse.stable_equivalence
#print axioms WilsonPublicCheck.Sparse.equivalent_selected
#print axioms WilsonPublicCheck.Sparse.suffices_interlaced
#print axioms WilsonPublicCheck.Sparse.sparse_criterion
#print axioms WilsonPublicCheck.Sparse.phase_criterion
#print axioms WilsonPublicCheck.Sparse.sparse_failure
#print axioms WilsonPublicCheck.Sparse.countable_criterion
