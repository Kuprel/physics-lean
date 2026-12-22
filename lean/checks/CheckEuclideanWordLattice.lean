import math.EuclideanWordLattice

/-!
# Lattice gauge theory supplies admissible separated tables
-/
namespace CheckEuclideanWordLattice
set_option autoImplicit false
open Theory Theory.EuclideanWord Theory.EuclideanWord.Kernel Theory.WilsonTransfer
open Filter Topology MeasureTheory SpatialSource

/-- Wilson's lattice gauge theory gives an admissible table, equal to the transfer-matrix
correlation function, for any compact gauge group, finite spatial graph and coupling β ≥ 0. -/
example {G N E V : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
    (s t : E → V) (R : Colour G N) [Fintype E] [Fintype V] [Nonempty N]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (ν : Measure (V → G)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (μ : Measure (E → G)) [IsProbabilityMeasure μ] {β : ℝ} (hb : 0 ≤ β)
    (a : ℝ → C(E → G, ℝ)) (unit : ∀ i x, 0 ≤ a i x ∧ a i x ≤ 1) (cont : Continuous a) :
    Admissible (wilson s t R ν μ hb a unit cont).table ∧
      Regular (wilson s t R ν μ hb a unit cont).table :=
  ⟨(wilson_table s t R ν μ hb a unit cont).1, regular _ _ _ _ _ _ cont⟩

/-- A single insertion gives the ground-state expectation of the probe. -/
example {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (T : Step X) (g : Ground T)
    (symm : ∀ x y, T.K x y = T.K y x) (rp : ∀ u : C(X,ℝ), 0 ≤ ∫ x, u x * T.act u x ∂T.μ)
    {P : Type} (a : P → C(X,ℝ)) (ha : ∀ i x, 0 ≤ a i x ∧ a i x ≤ 1) (i : P) :
    (sample T g symm rp a ha).table [some i] =
      ((∫ x, a i x * (lat T g a [] x) ^ 2 ∂T.μ : ℝ) : ℂ) :=
  table_single T g symm rp a ha i

/-- If the lattice tables converge as the regulator is removed, every smooth response
converges. -/
example (D : ℕ → Data ℝ) {s : Table ℝ}
    (h : ∀ v, Tendsto (fun k => (D k).table v) atTop (𝓝 (s v))) (J : Source ℝ) :
    ∃ z : ℂ, Tendsto (fun k => Sample.sources (D k).toSystem.cyclic J) atTop (𝓝 z) :=
  lattice_converge D h J

/-- A lattice family and any other family of regulated systems whose tables approach each
other make the same smooth predictions in the limit. -/
example (D : ℕ → Data ℝ) (Q : ℕ → System ℝ)
    (h : ∀ v, Tendsto (fun k => (D k).table v - (Q k).M.table v) atTop (𝓝 0)) (J : Source ℝ) :
    Tendsto (fun k => Sample.sources (D k).toSystem.cyclic J - Sample.sources (Q k).cyclic J)
      atTop (𝓝 0) :=
  lattice_agree D Q h J

#print axioms Theory.EuclideanWord.Kernel.op_pos
#print axioms Theory.EuclideanWord.Kernel.op_norm
#print axioms Theory.EuclideanWord.Kernel.mult_pos
#print axioms Theory.EuclideanWord.Kernel.mult_cont
#print axioms Theory.EuclideanWord.Kernel.sample
#print axioms Theory.EuclideanWord.Kernel.table_eq
#print axioms Theory.EuclideanWord.Kernel.table_single
#print axioms Theory.EuclideanWord.Kernel.admissible
#print axioms Theory.EuclideanWord.Kernel.regular
#print axioms Theory.EuclideanWord.Kernel.system_table
#print axioms Theory.EuclideanWord.Kernel.wilson_ground
#print axioms Theory.EuclideanWord.Kernel.wilson
#print axioms Theory.EuclideanWord.Kernel.wilson_table
#print axioms Theory.EuclideanWord.Kernel.lattice_converge
#print axioms Theory.EuclideanWord.Kernel.lattice_agree

end CheckEuclideanWordLattice
