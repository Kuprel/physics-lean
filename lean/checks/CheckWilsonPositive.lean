import math.WilsonStrongCoupling

set_option autoImplicit false
open Filter Topology MeasureTheory Theory Theory.WilsonLocal Theory.WilsonInfinite
  Theory.WilsonVacuum Theory.SpecialColour Theory.WilsonStrongCoupling
open scoped InnerProductSpace ComplexConjugate

/-! The definitions behind the statements, written out, and tests of the hypotheses. -/

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : WilsonTransfer.Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)} {a : Axis}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {vec : HalfAlong G a →ₗ[ℂ] H} {T : H →L[ℂ] H}

/-- Positive means symmetric with a nonnegative quadratic form. -/
example (T : H →L[ℂ] H) : T.IsPositive ↔
    (∀ x y, ⟪T x,y⟫_ℂ = ⟪x,T y⟫_ℂ) ∧ ∀ x, 0 ≤ (⟪T x,x⟫_ℂ).re := Iff.rfl

/-- Reflection positivity in the plane halfway between the times 0 and 1. -/
example : Midplane P ↔ ∀ (s : Finset Cell) (F : C(Cell → G,ℝ)), (∀ e ∈ s, 0 ≤ e.1 0) →
    (∀ x y, (∀ e ∈ s, x e = y e) → F x = F y) →
      0 ≤ ∫ x, F (reflect x) * F (fun e => x (e.1 + Pi.single 0 1,e.2)) ∂P := Iff.rfl

/-- The same on a periodic lattice of side 2H. The reflection exchanges the times t and 1 - t.
A time link from t to t + 1 goes to the one from -t to 1 - t and is inverted. -/
example (x : Link 6 → G) (v : Site 6) : WilsonMidplane.midway x (v,0) =
    (x (Function.update v 0 (-(v 0)),0))⁻¹ := by
  rw [WilsonMidplane.midway_time]
  refine congrArg (fun s => (x (s,0))⁻¹) (funext fun k => ?_)
  by_cases h : k = 0
  · subst h
    simp [WilsonMidplane.back,WilsonMirror.turn]
  simp [WilsonMidplane.back,WilsonMirror.turn,h]
example (x : Link 6 → G) (v : Site 6) {i : Axis} (h : i ≠ 0) : WilsonMidplane.midway x (v,i) =
    x (Function.update v 0 (1 - v 0),i) := by
  rw [WilsonMidplane.midway_space x v h]
  refine congrArg (fun s => x (s,i)) (funext fun k => ?_)
  by_cases h : k = 0
  · subst h
    simp [WilsonMidplane.back,WilsonMirror.turn,side,sub_eq_neg_add]
  simp [WilsonMidplane.back,WilsonMirror.turn,side,h]
example (hb : 0 ≤ β) (F : C(Link 6 → G,ℝ)) (hF : ∀ x y : Link 6 → G,
    (∀ e, (1 ≤ (e.1 0).val ∧ if e.2 = 0 then (e.1 0).val < 3 else (e.1 0).val ≤ 3) →
      x e = y e) → F x = F y) :
    0 ≤ ∫ x, F (WilsonMidplane.midway x) * F x ∂law R ν 6 β :=
  WilsonMidplane.positive R ν (H := 3) rfl hb F hF

example (F : HalfAlong G a) (n : ℕ) : connectedAlong a P F n =
    ∫ x, conj (F.1 (reflectAlong a x)) * F.1 (fun e => x (e.1 + Pi.single a (n:ℤ),e.2)) ∂P -
      (∫ x, conj (F.1 (reflectAlong a x)) ∂P) * ∫ x, F.1 x ∂P := rfl

/-- With a gap the spectrum is a part of the segment [0,q] together with 1. -/
example (r : RealizesAlong a P vec T) (h : Limit R ν β P) (hb : 0 ≤ β) (hs : β ≤ 1/1152) :
    spectrum ℂ T ⊆ {1} ∪ Complex.ofReal '' Set.Icc 0 (576*β) :=
  (r.here h).spectrum_real (r.positive h hb) (by positivity) (r.strong_rate h hb hs)

/-- At strong coupling the state at every real time s > 0 is damped at least like (576 β)^s. -/
example (r : RealizesAlong a P vec T) (h : Limit R ν β P) (hb : 0 ≤ β) (hs : β ≤ 1/1152)
    {s : ℝ} (p : 0 < s) (ψ : H) (o : ⟪vec (oneAlong a),ψ⟫_ℂ = 0) :
    ‖PositiveStep.flow T s ψ‖ ≤ (576*β)^s * ‖ψ‖ :=
  ((r.here h).real_time (r.positive h hb) p).2.2.2.2.2 _ (by positivity) (r.strong_rate h hb hs)
    ψ o

end

/-- The hypotheses can be met at every coupling β ≥ 0. Here SU(3) at β = 6. -/
example : ∃ (P : Measure (Cell → SU 3)) (H : Type) (_ : NormedAddCommGroup H)
    (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (vec : HalfAlong (SU 3) 0 →ₗ[ℂ] H)
    (T : H →L[ℂ] H), Limit (defining 3) (haar 3) 6 P ∧ RealizesAlong 0 P vec T ∧
      T.IsPositive ∧ ∃ F, T (vec F) ≠ 0 ∧ ⟪vec (oneAlong 0),vec F⟫_ℂ = 0 := by
  obtain ⟨P,l,H,_,_,_,vec,T,r⟩ := special_transfer (n := 3) 6 0
  obtain ⟨F,_,o,z⟩ := (special_mass_finite (by norm_num) (by norm_num) l r).1
  exact ⟨P,H,_,_,_,vec,T,l,r,special_positive (by norm_num) l r,F,z,o⟩

#print axioms Theory.PositiveStep.half
#print axioms Theory.PositiveStep.convex
#print axioms Theory.PositiveStep.gap_iff
#print axioms Theory.PositiveStep.spectrum_unit
#print axioms Theory.PositiveStep.flow_gap
#print axioms Theory.WilsonMidplane.positive
#print axioms Theory.WilsonVacuum.Realizes.positive_iff
#print axioms Theory.WilsonVacuum.Realizes.positive
#print axioms Theory.WilsonVacuum.Realizes.real_time
#print axioms Theory.WilsonVacuum.RealizesAlong.positive
#print axioms Theory.WilsonVacuum.RealizesAlong.correlations
#print axioms Theory.WilsonVacuum.RealizesAlong.gap_step
#print axioms Theory.WilsonVacuum.RealizesAlong.effective_mass
#print axioms Theory.WilsonVacuum.Limit.regauge
#print axioms Theory.WilsonVacuum.Realizes.averaged
#print axioms Theory.WilsonVacuum.RealizesAlong.gauge_mass
#print axioms Theory.WilsonVacuum.RealizesAlong.gauge_step
#print axioms Theory.WilsonStrongCoupling.special_positive
#print axioms Theory.WilsonStrongCoupling.special_one_step
