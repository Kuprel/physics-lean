import math.EuclideanWordPrecision

/-!
# Separated data, reconstruction and a sharp warning about finite precision
-/
namespace CheckEuclideanWord
set_option autoImplicit false
open Theory Theory.EuclideanWord Filter Topology
open scoped Real

example {X : Type} {s : Table X} (h : Admissible s) :
    Function.Injective h.step ∧ DenseRange h.step ∧ h.sample.table = s :=
  ⟨h.injective,h.step_dense,h.reproduce⟩

example (h : Admissible Pulse.baseline) :
    h.sources (SpatialSource.silent ℝ) = 1 ∧ TimeEdge.Positive h.time :=
  ⟨Sample.silent_source h.cyclic,Sample.positive_energy h.cyclic⟩

example : Admissible Pulse.baseline ∧ Regular Pulse.baseline := by
  have h : (Pulse.model 0).table = Pulse.baseline := by
    funext w
    have a := Pulse.attenuation 0 w
    simp at a
    exact sub_eq_zero.mp a
  rw [← h]
  exact ⟨(Pulse.model 0).admissible,(Pulse.model 0).regular continuous_const⟩

example (r : Band) (p : 0 < r.val) :
    Sample.Equivalent (Pulse.cyclic p) (Pulse.model r).admissible.cyclic :=
  (Sample.duality_iff _ _ continuous_const
    ((Pulse.model r).admissible.regular_iff.mp ((Pulse.model r).regular continuous_const))).mp
      (Pulse.model r).admissible.reproduce.symm

example (r s : Band) (p : 0 < r.val) (q : 0 < s.val) (e : r ≠ s) :
    ¬ Sample.Equivalent (Pulse.cyclic p) (Pulse.cyclic q) :=
  fun h => e (Pulse.identify (congrFun
    ((Sample.duality_iff _ _ continuous_const continuous_const).mpr h) _))

example : Pulse.probability 8 π = 1 ∧ Pulse.probability 9 π = 0 :=
  ⟨Pulse.bright 4,Pulse.dark 4⟩

example : Pulse.probability 9 0 = 1 := by
  rw [Pulse.probability,(Pulse.evolution 9).zero,Pulse.projection,Pulse.chance]
  norm_num

example (w : List (Symbol ℝ)) : ‖Pulse.even 4 w - Pulse.odd 4 w‖ ≤ 2 * Real.exp (-4) := by
  simpa using Pulse.bound 4 w

#print axioms Theory.EuclideanWord.Admissible.injective
#print axioms Theory.EuclideanWord.Sample.realizable
#print axioms Theory.EuclideanWord.Sample.criterion
#print axioms Theory.EuclideanWord.Sample.positive_energy
#print axioms Theory.EuclideanWord.Sample.time_iff
#print axioms Theory.EuclideanWord.Sample.real_total
#print axioms Theory.EuclideanWord.Sample.unique_dynamics
#print axioms Theory.EuclideanWord.Admissible.reconstruct
#print axioms Theory.EuclideanWord.Admissible.detect
#print axioms Theory.EuclideanWord.finite_iff
#print axioms Theory.EuclideanWord.common_cluster
#print axioms Theory.EuclideanWord.one_cauchy
#print axioms Theory.EuclideanWord.independent
#print axioms Theory.EuclideanWord.cutoff_iff
#print axioms Theory.EuclideanWord.Pulse.instability
#print axioms Theory.EuclideanWord.Pulse.all_orders

end CheckEuclideanWord
