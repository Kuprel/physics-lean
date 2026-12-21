import math.UnsolvedTargets
import math.VolumeConvergence
import YangMills.PerturbativeMatching

/-!
# U25 with the November Wilson tables

The countable set of configurations depends only on the arity.
The selected hierarchies exist by the data in MatchedRun. The theorem
does not assume their equality. It characterizes the remaining tests.
-/
namespace WilsonPublicCheck.Volume
noncomputable section
set_option autoImplicit false
open Theory.VolumeSelection YangMills Wilson PerturbativeMatching
open Filter Topology Set

abbrev Group := {g : GaugeGroup // g.IsSimple}
abbrev Run (G : Group) := Σ r : Construction G.val, MatchedRun r
abbrev Sites (n : ℕ) := ↥(WilsonFamily.separated n)
abbrev Test (G : Group) (r : Run G) := Σ n : ℕ, (Fin n → r.1.family.Token) × Sites n

def read (G : Group) (r : Run G) (v : Test G r) (m : ℕ) :=
  periodValue r.2.kernels m v.2.1 v.2.2.val

abbrev UniqueVolumes := UnsolvedTargets.wilsonVolumeUniqueness (Test := Test) read

variable {G : Group} (r : Run G) {n : ℕ} (a : Fin n → r.1.family.Token)

def table (m : ℕ) (z : Sites n) := periodValue r.2.kernels m a z.val

def selected (p : Schedule) (z : Sites n) : ℂ :=
  let T := (r.1.refine p.val p.property).hierarchy
  T.correlation none (T.project ∘ a) z.val

theorem selection : refines (table r a) (selected r a) := by
  intro p
  let W := r.1.refine p.val p.property
  have h := (r.2.refinement p.val p.property).continuum
  constructor
  · exact continuousOn_iff_continuous_domRestrict.mp
      (h.reconstruction.smooth none (W.hierarchy.project ∘ a)).continuousOn
  refine ⟨⟨W.indices,W.increasing⟩,?_⟩
  intro K hK ε he
  have inside : (Subtype.val '' K : Set (Points n)) ⊆ WilsonFamily.separated n := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  filter_upwards [h.pointwise n a _ (hK.image continuous_subtype_val) inside ε he] with k hk
  intro z hz
  exact hk z.val (mem_image_of_mem _ hz)

theorem compact_convergence (h : UniqueVolumes) :
    onCompacts (table r a) (selected r a full) := by
  apply from_dense (selection r a) dense_univ
  intro z _
  exact (h G).2 r ⟨n,a,z⟩

/-- An exact test of the full thermodynamic limit using only the selected
infinite-volume hierarchies on a dense set of separated points. -/
theorem dense_tests (gap : ℕ → ℕ) (sample : ∀ n, Set (Sites n))
    (dense : ∀ n, Dense (sample n)) :
    UniqueVolumes ↔
      (∀ g : GaugeGroup, g.IsSimple → ∃ R : Construction g, Nonempty (MatchedRun R)) ∧
      (∀ (g : Group) (m : Run g) (k : ℕ) (v : Fin k → m.1.family.Token),
       ∀ p q, apart gap p q → ∀ z ∈ sample k, selected m v p z = selected m v q z) := by
  constructor
  · intro h
    constructor
    · intro g hg
      obtain ⟨R⟩ := (h ⟨g,hg⟩).1
      exact ⟨R.1,⟨R.2⟩⟩
    intro g m k v
    exact (dense_criterion (selection m v) (dense k) gap).mp (compact_convergence m v h)
  rintro ⟨exist,agree⟩ g
  obtain ⟨R,⟨M⟩⟩ := exist g.val g.property
  refine ⟨⟨⟨R,M⟩⟩,?_⟩
  rintro m ⟨k,v,z⟩
  have c := (dense_criterion (selection m v) (dense k) gap).mpr (agree g m k v)
  exact ⟨_,c.pointwise z⟩

theorem countably_many_sites :
    ∃ sample : ∀ n, Set (Sites n), ∀ n, (sample n).Countable ∧ Dense (sample n) := by
  choose s h using fun n => TopologicalSpace.exists_countable_dense (Sites n)
  exact ⟨s,h⟩

end
end WilsonPublicCheck.Volume

#print axioms WilsonPublicCheck.Volume.read
#print axioms WilsonPublicCheck.Volume.UniqueVolumes
#print axioms WilsonPublicCheck.Volume.table
#print axioms WilsonPublicCheck.Volume.selected
#print axioms WilsonPublicCheck.Volume.selection
#print axioms WilsonPublicCheck.Volume.compact_convergence
#print axioms WilsonPublicCheck.Volume.dense_tests
#print axioms WilsonPublicCheck.Volume.countably_many_sites
