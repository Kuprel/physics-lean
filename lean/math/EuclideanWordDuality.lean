import math.EuclideanWordCyclic
import math.EuclideanWordVariation
import math.GeneratorEdge

/-!
# A reconstruction test for normalized sources and the full Hamiltonian graph
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open CyclicDictionary HamiltonianDictionary SpatialSource MeasureTheory Set
open scoped InnerProductSpace

variable {X E K : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

namespace Sample
variable {M : Sample X E} {N : Sample X K} (m : M.Cyclic) (n : N.Cyclic)

def sources := functional (time m) M.A M.Ω

omit [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)] in
theorem silent_source : sources m (silent X) = 1 := SpatialSource.normalized _ _ M.normalized

abbrev Equivalent :=
  Duality M.Ω N.Ω (action (time m)) (action (time n)) (observe M.A id) (observe N.A id)
    (sources m) (sources n)

/-- No comparisons of coincident probes, real times or source integrals
are inputs on the left. The table consists of all finite separated words. -/
theorem duality_iff (a : Continuous M.A) (b : Continuous N.A) :
    M.table = N.table ↔ Equivalent m n := by
  constructor
  · intro h
    obtain ⟨U,p,_⟩ := (criterion m n).mp h
    have t := lift_time m n p.2.1
    refine ⟨U,p.1,t,p.2.2,fun J => ?_⟩
    exact (functional_map J a b U t p.2.2 M.Ω).trans (by rw [p.1]; rfl)
  · rintro ⟨U,v,t,q,_⟩
    exact Matches.table (U := U) ⟨v,lower_time m n t,q⟩

/-- In particular the same unitary carries the domains, Hamiltonians,
and every driven outgoing vector, for arbitrary initial states. -/
theorem unique_dynamics (a : Continuous M.A) (b : Continuous N.A)
    (h : M.table = N.table) :
    ∃! U : E ≃ₗᵢ[ℂ] K, Dictionary (physical m) (physical n) M.Ω N.Ω U ∧
      Conjugates (energy m) (energy n) U ∧
      ∀ J : Source X, ∀ x, U (ScatteringResponse.out (time m) (smear J M.A) x) =
        ScatteringResponse.out (time n) (smear J N.A) (U x) := by
  obtain ⟨U,p,_⟩ := (criterion m n).mp h
  have t := lift_time m n p.2.1
  have d : Dictionary (physical m) (physical n) M.Ω N.Ω U := by
    refine ⟨p.1,?_⟩
    rintro (s|i)
    · exact t s
    · exact p.2.2 i
  exact ⟨U,⟨d,transport m n p.2.1,fun J => out_map J a b U t p.2.2⟩,
    fun _ q => CyclicDictionary.unique (real_total m) q.1 d⟩

variable [FiniteDimensional ℝ X] [Measure.IsOpenPosMeasure (volume : Measure X)]

theorem weak_iff (a : Continuous M.A) (b : Continuous N.A) {l r : ℝ} (lr : l < r) :
    Weak (Ioo l r ×ˢ univ) (sources m) (sources n) ↔ M.table = N.table := by
  rw [duality_iff m n a b]
  exact positive_source_iff (adj := id) (positive_energy m) (positive_energy n)
    (stationary m) (stationary n) a b (fun i x y => (M.positive i).isSymmetric x y)
    (fun i x y => (N.positive i).isSymmetric x y) (real_total m) (real_total n) lr

end Sample

namespace Admissible
variable {s t : Table X} (h : Admissible s) (k : Admissible t)

abbrev time := Sample.time h.cyclic
abbrev sources := Sample.sources h.cyclic

theorem reconstruct (a : Regular s) (b : Regular t) :
    s = t ↔ Duality h.vacuumVector k.vacuumVector (action h.time) (action k.time)
      (observe h.observable id) (observe k.observable id) h.sources k.sources := by
  have e := Sample.duality_iff h.cyclic k.cyclic (h.regular_iff.mp a) (k.regular_iff.mp b)
  rw [h.reproduce,k.reproduce] at e
  exact e

theorem detect [FiniteDimensional ℝ X] [Measure.IsOpenPosMeasure (volume : Measure X)]
    (a : Regular s) (b : Regular t) {l r : ℝ} (lr : l < r) :
    Weak (Ioo l r ×ˢ univ) h.sources k.sources ↔ s = t := by
  have e := Sample.weak_iff h.cyclic k.cyclic (h.regular_iff.mp a) (k.regular_iff.mp b) lr
  rw [h.reproduce,k.reproduce] at e
  exact e

end Admissible

end
end Theory.EuclideanWord
