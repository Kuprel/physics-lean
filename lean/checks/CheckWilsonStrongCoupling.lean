import math.WilsonStrongCoupling

set_option autoImplicit false
open Filter Topology MeasureTheory Theory Theory.WilsonLocal Theory.WilsonInfinite
open scoped InnerProductSpace ComplexConjugate

/-! The definitions behind the statements, written out. -/

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] (R : WilsonTransfer.Colour G N) (ν : Measure G)
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} (hb : 0 ≤ β) (hs : β ≤ 1/1152)

example (L : ℕ) (x : Link L → G) (v : Axis → ℤ) (i : Axis) :
    unroll L x (v,i) = x (fun a => ((v a : ℤ) : ZMod L),i) := rfl
example (f : C(Cell → G,ℝ)) :
    Tendsto (fun n : ℕ => ∫ x, f (unroll (n+1) x) ∂law R ν (n+1) β)
      atTop (𝓝 (∫ x, f x ∂state R ν β)) := state_tendsto R ν hb hs f
example (x : Cell → G) (v : Axis → ℤ) (i : Axis) : WilsonVacuum.reflect x (v,i) =
    if i = 0 then (x (Function.update v 0 (if i = 0 then -(v 0) - 1 else -(v 0)),i))⁻¹
    else x (Function.update v 0 (if i = 0 then -(v 0) - 1 else -(v 0)),i) := rfl
example (F : WilsonVacuum.Half G) (x : Cell → G) :
    (WilsonVacuum.later F).1 x = F.1 (fun e => x (e.1 + Pi.single 0 1,e.2)) := rfl
example (F : C(Cell → G,ℂ)) : F ∈ WilsonVacuum.Half G ↔ ∃ s : Finset Cell,
    (∀ e ∈ s, 0 ≤ e.1 0) ∧ ∀ x y, (∀ e ∈ s, x e = y e) → F x = F y := Iff.rfl
example (g : SpecialColour.SU 3) :
    (WilsonStrongCoupling.defining 3).trace g = g.1.trace.re / (Fintype.card (Fin 3) : ℝ) := rfl
end

#print axioms Theory.WilsonAreaLaw.loop_reduction
#print axioms Theory.WilsonAreaLaw.slab_decay
#print axioms Theory.WilsonAreaLaw.area_law
#print axioms Theory.WilsonAreaLaw.area_perimeter
#print axioms Theory.WilsonAreaLaw.static_energy
#print axioms Theory.WilsonMirror.mirror_law
#print axioms Theory.WilsonMirror.positive
#print axioms Theory.WilsonInfinite.local_decay
#print axioms Theory.WilsonInfinite.exists_state
#print axioms Theory.WilsonInfinite.state_prob
#print axioms Theory.WilsonInfinite.state_tendsto
#print axioms Theory.WilsonInfinite.state_gibbs
#print axioms Theory.WilsonInfinite.gibbs_unique
#print axioms Theory.WilsonInfinite.shift_state
#print axioms Theory.WilsonInfinite.cluster
#print axioms Theory.ReflectionGap.doubling
#print axioms Theory.ReflectionGap.realize
#print axioms Theory.ReflectionGap.transfer
#print axioms Theory.ReflectionGap.gap
#print axioms Theory.ReflectionGap.spectrum_gap
#print axioms Theory.WilsonVacuum.reflect_law
#print axioms Theory.WilsonVacuum.positive
#print axioms Theory.WilsonVacuum.cluster_complex
#print axioms Theory.WilsonVacuum.excited
#print axioms Theory.WilsonVacuum.mass_gap
#print axioms Theory.WilsonStrongCoupling.area_law
#print axioms Theory.WilsonStrongCoupling.special_area_law
#print axioms Theory.WilsonStrongCoupling.special_mass_gap
