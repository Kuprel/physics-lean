import math.WilsonStrongCoupling

set_option autoImplicit false
open Filter Topology MeasureTheory Theory Theory.WilsonLocal Theory.WilsonInfinite
  Theory.WilsonVacuum
open scoped InnerProductSpace ComplexConjugate

/-! The definitions behind the statements, written out, and two tests of the hypotheses. -/

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : WilsonTransfer.Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)} {a : Axis}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {vec : HalfAlong G a →ₗ[ℂ] H} {T : H →L[ℂ] H}

/-- An infinite-volume limit is a limit of the means on periodic lattices of side 2n+2. -/
example (p : IsProbabilityMeasure P) (l : Filter ℕ) (nb : l.NeBot) (hl : l ≤ atTop)
    (h : ∀ f : C(Cell → G,ℝ), Tendsto (fun n : ℕ =>
      ∫ x, f (unroll (2*n+1+1) x) ∂law R ν (2*n+1+1) β) l (𝓝 (∫ x, f x ∂P))) : Limit R ν β P :=
  ⟨p,l,nb,hl,fun f => by simpa only [torus_integral] using h f⟩

example (x : Cell → G) (v : Axis → ℤ) (i : Axis) : reflectAlong a x (v,i) =
    if i = a then (x (Function.update v a (-(v a) - 1),i))⁻¹
    else x (Function.update v a (-(v a)),i) := rfl
example (F : C(Cell → G,ℂ)) : F ∈ HalfAlong G a ↔ ∃ s : Finset Cell,
    (∀ e ∈ s, 0 ≤ e.1 a) ∧ ∀ x y, (∀ e ∈ s, x e = y e) → F x = F y := Iff.rfl
example (F : HalfAlong G a) (x : Cell → G) :
    (laterAlong a F).1 x = F.1 (fun e => x (e.1 + Pi.single a 1,e.2)) := rfl
example (x : Cell → G) : (oneAlong a : HalfAlong G a).1 x = 1 := rfl

example (h : (Axis → ℤ) → G) (x : Cell → G) (v : Axis → ℤ) (i : Axis) :
    regauge h x (v,i) = h v * x (v,i) * (h (v + Pi.single i 1))⁻¹ := rfl
example (F : HalfAlong G a) : GaugeInvariant F.1 ↔
    ∀ (h : (Axis → ℤ) → G) (x : Cell → G), F.1 (regauge h x) = F.1 x := Iff.rfl

/-- Along axis zero this is the transfer operator of `math.WilsonVacuum`. -/
example (x : Cell → G) : reflectAlong 0 x = reflect x := by
  funext e
  change (if e.2 = 0 then _ else _) = if e.2 = 0 then (x (flip e))⁻¹ else x (flip e)
  unfold WilsonVacuum.flip
  split_ifs <;> rfl

/-- The hypothesis β > 0 is needed. At β = 0 nothing orthogonal to the vacuum survives. -/
example (r : RealizesAlong a P vec T) (h : Limit R ν 0 P) (ψ : H)
    (o : ⟪vec (oneAlong a),ψ⟫_ℂ = 0) : T ψ = 0 :=
  norm_le_zero_iff.mp ((r.strong_rate h le_rfl (by norm_num) ψ o).trans_eq (by simp))

/-- The two bounds on the mass are consistent: a lower bound on the mass which T satisfies
never exceeds the upper bound. -/
example (r : RealizesAlong a P vec T) (h : Limit R ν β P) (hβ : 0 < β) (hs : β ≤ 1/1152)
    (hr : ∃ g, R.ρ g ≠ 1) : Real.log (1/β) - Real.log 576 ≤
      140 * β + 4 * Real.log (1/β) + Real.log (49152 * (Fintype.card N : ℝ)^10) :=
  (r.mass_between h hβ hs hr).2 _ fun F _ => (r.mass_between h hβ hs hr).1 (vec F)

end

#print axioms Theory.WilsonPair.tube_floor
#print axioms Theory.WilsonPair.variance_ge
#print axioms Theory.WilsonPair.torus_tube
#print axioms Theory.WilsonVacuum.upper_regauge
#print axioms Theory.WilsonInfinite.cluster_rate
#print axioms Theory.WilsonVacuum.Realizes.gap_iff
#print axioms Theory.WilsonVacuum.exists_limit
#print axioms Theory.WilsonVacuum.Limit.translate
#print axioms Theory.WilsonVacuum.Limit.reflective
#print axioms Theory.WilsonVacuum.Limit.unique
#print axioms Theory.WilsonVacuum.Limit.tube
#print axioms Theory.WilsonVacuum.transfer_exists
#print axioms Theory.WilsonVacuum.Realizes.floor
#print axioms Theory.WilsonVacuum.Realizes.finite_gap
#print axioms Theory.WilsonVacuum.Realizes.mass_le
#print axioms Theory.WilsonVacuum.Realizes.strong_rate
#print axioms Theory.WilsonVacuum.turn_law
#print axioms Theory.WilsonVacuum.Limit.turn
#print axioms Theory.WilsonVacuum.Limit.along
#print axioms Theory.WilsonVacuum.RealizesAlong.same_mass
#print axioms Theory.WilsonVacuum.RealizesAlong.finite_gap
#print axioms Theory.WilsonVacuum.RealizesAlong.mass_le
#print axioms Theory.WilsonVacuum.RealizesAlong.mass_between
#print axioms Theory.WilsonStrongCoupling.special_moves
#print axioms Theory.WilsonStrongCoupling.special_transfer
#print axioms Theory.WilsonStrongCoupling.special_mass_finite
#print axioms Theory.WilsonStrongCoupling.special_mass_between
