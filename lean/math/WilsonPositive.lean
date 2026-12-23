import math.WilsonMidplane
import math.WilsonVacuumAxes
import math.PositiveStep

/-!
# One step in time is a positive operator

T is one time step of the lattice theory on ℤ^d (`WilsonHalfSpace`). For a local observable F
of the half space ⟨F, T F⟩ is the mean of F(θx)* F(x one step later). The two factors are
mirror images in the plane halfway between the times 0 and 1. So T is positive exactly when
the state is reflection positive in that plane (`Realizes.positive_iff`).

The Wilson laws on even periodic lattices have this property for β ≥ 0 (`WilsonMidplane`),
and it passes to every infinite-volume limit. So T is positive at every β ≥ 0, along every
axis, for every compact second countable gauge group (`RealizesAlong.positive`).

What this adds to a self-adjoint T:

* the connected correlations of an observable with its later copies are nonnegative,
  decreasing and log-convex in time (`Realizes.correlations`);
* a mass gap can be tested with one time step (`Realizes.gap_step`), and the decay of one
  observable over any single step bounds the lattice mass from above
  (`Realizes.effective_mass`);
* T is e^(-H) in the sense that it has positive powers T^s for all real s > 0, and these
  have the same gap per unit time (`Realizes.real_time`).

The lattice spacing is fixed. No lower bound on the mass follows from positivity.
-/

set_option autoImplicit false

namespace Theory.WilsonVacuum
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open scoped InnerProductSpace ComplexConjugate
noncomputable section

/-! ## Positivity of T is reflection positivity between two time slices -/

section
variable [Extra]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- Reflection positivity in the plane halfway between the times 0 and 1. The observable F
uses links at nonnegative times. One factor is reflected at time 0 and the other is moved one
step later, so the two are mirror images in that plane. -/
def Midplane (P : Measure (Cell → G)) : Prop :=
  ∀ (s : Finset Cell) (F : C(Cell → G,ℝ)), (∀ e ∈ s, 0 ≤ e.1 0) → Uses s F →
    0 ≤ ∫ x, F (reflect x) * F (shift (Pi.single 0 1) x) ∂P

variable {P : Measure (Cell → G)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {vec : Half G →ₗ[ℂ] H} {T : H →L[ℂ] H}

namespace Realizes

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
theorem step_mean (r : Realizes P vec T) (F : Half G) : ⟪vec F,T (vec F)⟫_ℂ =
    ∫ x, conj (F.1 (reflect x)) * F.1 (shift (Pi.single 0 1) x) ∂P := by
  rw [r.step,r.pairing]
  rfl

/-- **The time step is positive exactly when the state is reflection positive in the plane
halfway between two time slices.** -/
theorem positive_iff [IsProbabilityMeasure P] (r : Realizes P vec T) :
    T.IsPositive ↔ Midplane P := by
  have c := reflect_cont (G := G)
  have d := shift_cont (G := G) (Pi.single 0 1)
  constructor
  · intro p s F up u
    let E : Half G := ⟨⟨fun x => (F x : ℂ),by fun_prop⟩,s,up,
      fun x y q => congrArg Complex.ofReal (u x y q)⟩
    have a := p.re_inner_nonneg_right (vec E)
    have b : ∫ x, conj (E.1 (reflect x)) * E.1 (shift (Pi.single 0 1) x) ∂P =
        ((∫ x, F (reflect x) * F (shift (Pi.single 0 1) x) ∂P : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change conj ((F (reflect x) : ℝ) : ℂ) * ((F (shift (Pi.single 0 1) x) : ℝ) : ℂ) = _
      rw [Complex.conj_ofReal,← Complex.ofReal_mul]
    rw [r.step_mean,b] at a
    exact a
  intro m
  refine ContinuousLinearMap.isPositive_def'.mpr ⟨r.self,fun ψ => ?_⟩
  change 0 ≤ (⟪T ψ,ψ⟫_ℂ).re
  rw [r.symm]
  refine r.dense.induction_on (p := fun ψ => 0 ≤ (⟪ψ,T ψ⟫_ℂ).re) ψ
    (isClosed_le continuous_const (by fun_prop)) fun F => ?_
  rw [r.step_mean]
  obtain ⟨s,up,u⟩ := F.2
  have a := m s ⟨fun x => (F.1 x).re,by fun_prop⟩ up fun x y q => congrArg Complex.re (u x y q)
  have b := m s ⟨fun x => (F.1 x).im,by fun_prop⟩ up fun x y q => congrArg Complex.im (u x y q)
  refine (add_nonneg a b).trans_eq ?_
  simp only [ContinuousMap.coe_mk]
  rw [← integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop))]
  refine Eq.trans ?_ (integral_re (cont_int (P := P)
    (f := fun x => conj (F.1 (reflect x)) * F.1 (shift (Pi.single 0 1) x)) (by fun_prop)))
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp

/-! ## Consequences for correlations and the gap -/

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
/-- For a positive time step the connected correlations of every local observable with its
later copies are real and nonnegative. They decrease with time and are log-convex, so the
ratio of successive correlations never decreases. -/
theorem correlations (r : Realizes P vec T) (p : T.IsPositive) (F : Half G) (n : ℕ) :
    0 ≤ (connected P F n).re ∧ (connected P F n).im = 0 ∧
      (connected P F (n+1)).re ≤ (connected P F n).re ∧
      (connected P F (n+1)).re^2 ≤ (connected P F n).re * (connected P F (n+2)).re := by
  simp only [r.connected_excite]
  exact ⟨(PositiveStep.real p _ n).1,(PositiveStep.real p _ n).2,
    PositiveStep.decreasing p r.norm _ (Nat.le_succ n),PositiveStep.convex p _ n⟩

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
/-- A bound q for T off the vacuum is a bound for every ratio of successive correlations. -/
theorem ratio_le (r : Realizes P vec T) (p : T.IsPositive) {q : ℝ}
    (g : ∀ ψ, ⟪vec one,ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ q * ‖ψ‖) (F : Half G) (n : ℕ) :
    (connected P F (n+1)).re ≤ q * (connected P F n).re := by
  simp only [r.connected_excite]
  exact PositiveStep.rate p r.fixed g (r.excite_orth F) n

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
/-- **For a positive time step a mass gap is visible after one step.** The bound q for T off
the vacuum holds if and only if each local observable loses the factor q between the time
separations 0 and 1. Compare `Realizes.gap_iff`, which needs all separations. -/
theorem gap_step (r : Realizes P vec T) (p : T.IsPositive) {q : ℝ} (hq : 0 ≤ q) :
    (∀ ψ, ⟪vec one,ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ q * ‖ψ‖) ↔
      ∀ F, (connected P F 1).re ≤ q * (connected P F 0).re := by
  refine ⟨fun g F => r.ratio_le p g F 0,fun g => (PositiveStep.gap_iff p r.fixed hq).mpr ?_⟩
  -- pass from observables to all states by projecting out the vacuum
  let E (ψ : H) := ψ - ⟪vec one,ψ⟫_ℂ • vec one
  have c : Continuous E := by unfold E; fun_prop
  have all : ∀ ψ, (⟪E ψ,T (E ψ)⟫_ℂ).re ≤ q * ‖E ψ‖^2 := fun ψ =>
    r.dense.induction_on (p := fun ψ => (⟪E ψ,T (E ψ)⟫_ℂ).re ≤ q * ‖E ψ‖^2) ψ
      (isClosed_le (by fun_prop) (by fun_prop)) fun F => by
        have a := g F
        rw [r.connected_excite,r.connected_excite,pow_one,pow_zero] at a
        refine a.trans_eq ?_
        change q * (⟪excite vec F,excite vec F⟫_ℂ).re = _
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
  intro ψ o
  have a := all ψ
  have z : E ψ = ψ := by simp only [E,o,zero_smul,sub_zero]
  rwa [z] at a

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
/-- **Every effective mass is an upper bound for the lattice mass.** Here m is any number such
that T is at most e^(-m) off the vacuum. By `correlations` the bounds improve with n. -/
theorem effective_mass (r : Realizes P vec T) (p : T.IsPositive) {m : ℝ}
    (g : ∀ ψ, ⟪vec one,ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ Real.exp (-m) * ‖ψ‖) (F : Half G) (n : ℕ)
    (h : 0 < (connected P F (n+1)).re) :
    m ≤ Real.log ((connected P F n).re / (connected P F (n+1)).re) := by
  have a := r.ratio_le p g F n
  rw [Real.le_log_iff_exp_le (div_pos (h.trans_le (r.correlations p F n).2.2.1) h),
    le_div_iff₀ h]
  have b := mul_le_mul_of_nonneg_left a (Real.exp_pos m).le
  rwa [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at b

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
/-- With a bound q off the vacuum, the spectrum of a positive time step is contained in the
real interval [0,q] together with the point 1. -/
theorem spectrum_real [CompactSpace G] (r : Realizes P vec T) (p : T.IsPositive) {q : ℝ}
    (hq : 0 ≤ q) (g : ∀ ψ, ⟪vec one,ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ q * ‖ψ‖) :
    spectrum ℂ T ⊆ {1} ∪ Complex.ofReal '' Set.Icc 0 q := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := PositiveStep.spectrum_unit p r.norm hz
  refine (r.spectrum_gap hq ((r.gap_iff hq).mp g) hz).imp id fun b => ?_
  rw [Metric.mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg hx.1] at b
  exact ⟨x,⟨hx.1,b⟩,rfl⟩

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
/-- **Real Euclidean time.** A positive time step has positive powers T^s for all real s > 0.
They form a semigroup of contractions, agree with Tⁿ at integers and fix the vacuum. If T is
at most q off the vacuum, then T^s is at most q^s there. -/
theorem real_time (r : Realizes P vec T) (p : T.IsPositive) {s : ℝ} (hs : 0 < s) :
    (PositiveStep.flow T s).IsPositive ∧ ‖PositiveStep.flow T s‖ ≤ 1 ∧
      PositiveStep.flow T s (vec one) = vec one ∧
      (∀ t, 0 < t → PositiveStep.flow T (s+t) = PositiveStep.flow T s * PositiveStep.flow T t) ∧
      (∀ n : ℕ, 0 < n → PositiveStep.flow T n = T^n) ∧
      ∀ q, 0 ≤ q → (∀ ψ, ⟪vec one,ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ q * ‖ψ‖) →
        ∀ ψ, ⟪vec one,ψ⟫_ℂ = 0 → ‖PositiveStep.flow T s ψ‖ ≤ q^s * ‖ψ‖ :=
  ⟨PositiveStep.flow_positive T s,PositiveStep.flow_norm p r.norm hs,
    PositiveStep.flow_fixed p r.norm r.unit r.fixed hs,fun _ ht => PositiveStep.flow_add hs ht,
    fun _ hn => PositiveStep.flow_nat p hn,
    fun _ hq g _ o => PositiveStep.flow_gap p r.norm r.fixed hq g hs o⟩

end Realizes
end

/-! ## Limits of the periodic lattices -/

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- Every infinite-volume limit with β ≥ 0 is reflection positive in the plane halfway between
two time slices. -/
theorem Limit.midplane (h : Limit R ν β P) (hb : 0 ≤ β) : Midplane P := by
  intro s F up hF
  obtain ⟨l,nb,hl,t⟩ := h.tends
  let u : Axis → ℤ := Pi.single 0 1
  refine ge_of_tendsto (t (F.comp ⟨reflect,reflect_cont⟩ * F.comp (shiftMap u))) ?_
  filter_upwards [(eventually_ge_atTop (s.sup size + 1)).filter_mono hl] with k hk
  rw [torus_integral]
  have w : wrapSite (2*k+1+1) u = side (2*k+1+1) 0 := by
    have a := wrap_add (2*k+1+1) 0 0
    have z : wrapSite (2*k+1+1) 0 = 0 := funext fun _ => Int.cast_zero
    rwa [z,zero_add,zero_add] at a
  have g := WilsonMidplane.positive (L := 2*k+1+1) R ν (H := k+1) (by omega) hb
    ((F.comp (shiftMap u)).comp (unrollMap (2*k+1+1))) fun x y q => hF _ _ fun i hi => q _ ?_
  · refine g.trans_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))
    change F (shift u (unroll _ (WilsonMidplane.midway x))) * F (shift u (unroll _ x)) =
      F (reflect (unroll _ x)) * F (shift u (unroll _ x))
    rw [shift_unroll u (WilsonMidplane.midway x),w,WilsonMidplane.midway_mirror,unroll_mirror]
  obtain ⟨t,ht⟩ := Int.eq_ofNat_of_zero_le (up i hi)
  have b : t + 1 ≤ k := by
    have a := (coord_le i 0).trans (Finset.le_sup (f := size) hi)
    rw [ht,Int.natAbs_natCast] at a
    omega
  have v : WilsonMirror.height (wrap (2*k+1+1) (i.1 + u,i.2)).1 = t+1 := by
    have a : (i.1 + u) 0 = ((t+1 : ℕ) : ℤ) := by simp [u,ht]
    change (((i.1 + u) 0 : ℤ) : ZMod (2*k+1+1)).val = t+1
    rw [a,Int.cast_natCast,ZMod.val_natCast_of_lt (by omega)]
  unfold WilsonMidplane.Upper
  rw [v]
  split_ifs <;> omega

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H}

/-- **The time step is a positive operator** in every infinite-volume limit with β ≥ 0. -/
theorem Realizes.positive {vec : Half G →ₗ[ℂ] H} (r : Realizes P vec T) (h : Limit R ν β P)
    (hb : 0 ≤ β) : T.IsPositive := by
  have := h.prob
  exact r.positive_iff.mpr (h.midplane hb)

/-- One step along any axis is a positive operator, in every infinite-volume limit with
β ≥ 0. -/
theorem RealizesAlong.positive {a : Axis} {vec : HalfAlong G a →ₗ[ℂ] H}
    (r : RealizesAlong a P vec T) (h : Limit R ν β P) (hb : 0 ≤ β) : T.IsPositive :=
  (r.here h).positive h hb

/-- Connected correlation of an observable with its copy n steps later along the axis a. -/
def connectedAlong (a : Axis) (P : Measure (Cell → G)) (F : HalfAlong G a) (n : ℕ) : ℂ :=
  ∫ x, conj (F.1 (reflectAlong a x)) * F.1 (shift (Pi.single a (n:ℤ)) x) ∂P -
    (∫ x, conj (F.1 (reflectAlong a x)) ∂P) * ∫ x, F.1 x ∂P

omit [Nonempty N] in
theorem connected_across (h : Limit R ν β P) (a : Axis) (F : Half G) (n : ℕ) :
    connectedAlong a P (across a F) n = connected P F n := by
  have c := reflect_cont (G := G)
  have d := shift_cont (G := G) (Pi.single 0 (n:ℤ))
  have m := h.turn (swap a)
  have e (x : Cell → G) : turn (swap a) (reflectAlong a x) = reflect (turn (swap a) x) := by
    rw [← reflect_turn,turn_turn]
  have f (x : Cell → G) : turn (swap a) (shift (Pi.single a (n:ℤ)) x) =
      shift (Pi.single 0 (n:ℤ)) (turn (swap a) x) := by
    rw [← shift_turn,turn_turn]
  simp only [connectedAlong,connected,across_apply,e,f]
  exact congrArg₂ (· - ·) (mean_comp m ⟨fun x => conj (F.1 (reflect x)) *
      F.1 (shift (Pi.single 0 (n:ℤ)) x),by fun_prop⟩)
    (congrArg₂ (· * ·) (mean_comp m ⟨fun x => conj (F.1 (reflect x)),by fun_prop⟩)
      (mean_comp m F.1))

section
variable {a : Axis} {vec : HalfAlong G a →ₗ[ℂ] H}

/-- Along every axis and at every β ≥ 0, the connected correlations of a local observable with
its later copies are real, nonnegative, decreasing and log-convex. -/
theorem RealizesAlong.correlations (r : RealizesAlong a P vec T) (h : Limit R ν β P)
    (hb : 0 ≤ β) (F : HalfAlong G a) (n : ℕ) :
    0 ≤ (connectedAlong a P F n).re ∧ (connectedAlong a P F n).im = 0 ∧
      (connectedAlong a P F (n+1)).re ≤ (connectedAlong a P F n).re ∧
      (connectedAlong a P F (n+1)).re^2 ≤
        (connectedAlong a P F n).re * (connectedAlong a P F (n+2)).re := by
  obtain ⟨E,rfl⟩ := (across a).surjective F
  simp only [connected_across h]
  exact (r.here h).correlations (r.positive h hb) E n

/-- **At every β ≥ 0 a mass gap is visible after one step.** The lattice mass is at least
-log q if and only if every local observable loses the factor q in its first step. -/
theorem RealizesAlong.gap_step (r : RealizesAlong a P vec T) (h : Limit R ν β P) (hb : 0 ≤ β)
    {q : ℝ} (hq : 0 ≤ q) : (∀ ψ, ⟪vec (oneAlong a),ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ q * ‖ψ‖) ↔
      ∀ F, (connectedAlong a P F 1).re ≤ q * (connectedAlong a P F 0).re := by
  refine ((r.here h).gap_step (r.positive h hb) hq).trans ⟨fun g F => ?_,fun g E => ?_⟩
  · obtain ⟨E,rfl⟩ := (across a).surjective F
    simpa only [connected_across h] using g E
  simpa only [connected_across h] using g (across a E)

/-- At every β ≥ 0 the effective mass of any local observable, at any time, is an upper bound
for the lattice mass. -/
theorem RealizesAlong.effective_mass (r : RealizesAlong a P vec T) (h : Limit R ν β P)
    (hb : 0 ≤ β) {m : ℝ} (g : ∀ ψ, ⟪vec (oneAlong a),ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ Real.exp (-m) * ‖ψ‖)
    (F : HalfAlong G a) (n : ℕ) (k : 0 < (connectedAlong a P F (n+1)).re) :
    m ≤ Real.log ((connectedAlong a P F n).re / (connectedAlong a P F (n+1)).re) := by
  obtain ⟨E,rfl⟩ := (across a).surjective F
  rw [connected_across h] at k
  simp only [connected_across h]
  exact (r.here h).effective_mass (r.positive h hb) g E n k

end

end
end
end Theory.WilsonVacuum
