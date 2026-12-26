import math.WilsonPositive

/-!
# Only gauge invariant states survive a time step

The Hilbert space of `math.WilsonHalfSpace` contains the states of all local observables of
the half space, gauge invariant or not. Every infinite-volume limit of the periodic lattices
is gauge invariant (`Limit.regauge`). It follows that one time step removes everything that
depends on the gauge. T (vec F) is the state of the average of F, one step later, over all
changes of gauge at the later sites. This average is again a local observable, and it is
gauge invariant (`Realizes.averaged`).

So the lattice mass is the mass of the gauge invariant states:

* a bound for T on gauge invariant local observables of mean zero is a bound for T off the
  vacuum, at every real β (`RealizesAlong.gauge_mass`);
* for β ≥ 0, where T is positive, one step is enough. The lattice mass is at least -log q
  if and only if every gauge invariant local observable loses the factor q between the time
  separations 0 and 1 (`RealizesAlong.gauge_step`).

The lattice spacing is fixed. These are criteria for a gap, and they do not prove one.
-/

set_option autoImplicit false

namespace Theory.WilsonVacuum
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open scoped InnerProductSpace ComplexConjugate
noncomputable section

/-! ## Changes of gauge on a torus -/

section
variable [Extra]
variable {L : ℕ} {G : Type} [Group G]

/-- A change of gauge on the periodic lattice. -/
def regaugeTorus (g : Site L → G) : (Link L → G) → Link L → G :=
  gauge (fun e : Link L => e.1) (fun e => e.1 + side L e.2) g

theorem corner_regauge (g : Site L → G) (x : Link L → G) (v : Site L) (i j : Axis) :
    corner (regaugeTorus g x) v i j = g v * corner x v i j * (g v)⁻¹ := by
  simp only [corner,regaugeTorus,WilsonTransfer.gauge]
  rw [add_right_comm v (side L j) (side L i)]
  group

variable [NeZero L] {N : Type} [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] (R : Colour G N) (ν : Measure G)
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

/-- The Wilson law on a torus is invariant under every change of gauge. -/
theorem regauge_law (β : ℝ) (g : Site L → G) :
    MeasurePreserving (regaugeTorus g) (law R ν L β) (law R ν L β) := by
  have : ν.IsMulRightInvariant := haar_right ν
  have k : MeasurePreserving (regaugeTorus g) (Measure.pi fun _ : Link L => ν)
      (Measure.pi fun _ : Link L => ν) :=
    measurePreserving_pi _ _ fun e : Link L =>
      (measurePreserving_mul_right ν (g (e.1 + side L e.2))⁻¹).comp
        (measurePreserving_mul_left ν (g e.1))
  rw [WilsonMirror.law_eq]
  refine WilsonResampling.tilt_preserving _ _
    ⟨regaugeTorus g,gauge_cont _ _ continuous_const continuous_id⟩ k fun x => ?_
  refine congrArg (fun t : ℝ => Real.exp (-t)) (Finset.sum_congr rfl fun p _ => ?_)
  change β * (1 - R.trace (corner (regaugeTorus g x) p.1 p.2.val.1 p.2.val.2)) =
    β * (1 - R.trace (corner x p.1 p.2.val.1 p.2.val.2))
  rw [corner_regauge,R.invariant]

end

/-! ## Gauge invariance in infinite volume -/

section
variable [Extra]
variable {G : Type} [Group G]

/-- A change of gauge on ℤ^d near the origin, read on a large torus. -/
theorem unroll_regauge (k : ℕ) (g : (Axis → ℤ) → G) (x : Link (2*k+1+1) → G) {e : Cell}
    (he : size e + 1 ≤ k) : regauge g (unroll (2*k+1+1) x) e =
      unroll (2*k+1+1) (regaugeTorus (fun v => g fun a => (v a).valMinAbs) x) e := by
  have near {v : Axis → ℤ} (hv : ∀ a, (v a).natAbs ≤ k) :
      (fun a => (wrapSite (2*k+1+1) v a).valMinAbs) = v := funext fun a => by
    have := hv a
    refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl,?_,?_⟩ <;> push_cast <;> omega
  have a := near (v := e.1) fun a => (coord_le e a).trans (by omega)
  have b := near (v := e.1 + unit e.2) fun a => by
    have := coord_le e a
    simp only [Pi.add_apply,unit,Pi.single_apply]
    split_ifs <;> omega
  change _ = g (fun a => (wrapSite (2*k+1+1) e.1 a).valMinAbs) * x (wrap _ e) *
    (g fun a => ((wrapSite (2*k+1+1) e.1 + side (2*k+1+1) e.2 : Site (2*k+1+1)) a).valMinAbs)⁻¹
  rw [← wrap_add,a,b]
  rfl

theorem regauge_cont [TopologicalSpace G] [IsTopologicalGroup G] (g : (Axis → ℤ) → G) :
    Continuous (regauge g) := gauge_cont _ _ continuous_const continuous_id

variable {N : Type} [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- **Every infinite-volume limit is gauge invariant.** -/
theorem Limit.regauge (h : Limit R ν β P) (g : (Axis → ℤ) → G) :
    MeasurePreserving (WilsonVacuum.regauge g) P P := by
  have p := h.prob
  have c := regauge_cont g
  -- first for observables of finitely many links
  have loc {s : Finset Cell} {F : C(Cell → G,ℝ)} (u : Uses s F) :
      ∫ x, F (WilsonVacuum.regauge g x) ∂P = ∫ x, F x ∂P := by
    obtain ⟨l,nb,hl,t⟩ := h.tends
    refine tendsto_nhds_unique_of_eventuallyEq (t (F.comp ⟨_,c⟩)) (t F) ?_
    filter_upwards [(eventually_ge_atTop (s.sup size + 1)).filter_mono hl] with k hk
    have m := regauge_law (L := 2*k+1+1) R ν β fun v => g fun a => (v a).valMinAbs
    have i := integral_map (μ := law R ν (2*k+1+1) β) m.measurable.aemeasurable
      (f := fun x => F (unroll _ x)) (F.continuous.comp (unroll_cont _)).aestronglyMeasurable
    rw [m.map_eq] at i
    rw [torus_integral,torus_integral,i]
    refine integral_congr_ae (Eventually.of_forall fun x => u _ _ fun e he => ?_)
    exact unroll_regauge k g x (by have := Finset.le_sup (f := size) he; omega)
  -- then for all observables, by approximation
  refine preserve c fun f => sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _)))
  obtain ⟨s,F,u,d⟩ := uses_dense f (half_pos hε)
  have a := abs_le.mp (integral_close P d)
  have b := abs_le.mp (integral_close P (f := f.comp ⟨_,c⟩) (g := F.comp ⟨_,c⟩) fun x => d _)
  have e := loc u
  simp only [ContinuousMap.comp_apply,ContinuousMap.coe_mk] at b
  rw [zero_add,abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2,e]

end

/-! ## Averages over changes of gauge -/

section
variable [Extra]
variable {G : Type} [Group G]

/-- A change of gauge at the sites of V only. -/
def inside (V : Finset (Axis → ℤ)) (u : V → G) (v : Axis → ℤ) : G :=
  if h : v ∈ V then u ⟨v,h⟩ else 1

/-- Observables of the times up to 0 do not see changes of gauge at later sites. -/
theorem reflect_inside {V : Finset (Axis → ℤ)} (hV : ∀ v ∈ V, 1 ≤ v 0) (u : V → G)
    (x : Cell → G) {e : Cell} (he : 0 ≤ e.1 0) :
    reflect (regauge (inside V u) x) e = reflect x e := by
  have k : regauge (inside V u) x (flip e) = x (flip e) := by
    have a : (flip e).1 ∉ V := fun m => by
      have := hV _ m
      simp only [flip,Function.update_self] at this
      split_ifs at this <;> omega
    have b : (flip e).1 + unit (flip e).2 ∉ V := fun m => by
      have := hV _ m
      simp only [flip,Pi.add_apply,Function.update_self,unit,Pi.single_apply] at this
      by_cases z : e.2 = 0
      · simp only [z,ite_true] at this
        omega
      simp only [ite_eq_right z,ite_eq_right (Ne.symm z)] at this
      omega
    rw [regauge_apply,inside,inside,dite_eq_right a,dite_eq_right b,one_mul,inv_one,mul_one]
  simp only [reflect,k]

variable [TopologicalSpace G]

theorem inside_cont (V : Finset (Axis → ℤ)) : Continuous (inside (G := G) V) := by
  refine continuous_pi fun v => ?_
  unfold inside
  split_ifs
  · exact continuous_apply _
  exact continuous_const

variable [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν]

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
theorem average_cont (V : Finset (Axis → ℤ)) (F : C(Cell → G,ℂ)) :
    Continuous (Function.uncurry fun (x : Cell → G) (u : V → G) =>
      F (regauge (inside V u) x)) :=
  F.continuous.comp (gauge_cont _ _ ((inside_cont V).comp continuous_snd) continuous_fst)

/-- The average of an observable over all changes of gauge at the sites of V. -/
def average (V : Finset (Axis → ℤ)) (F : C(Cell → G,ℂ)) : C(Cell → G,ℂ) :=
  ⟨fun x => ∫ u, F (regauge (inside V u) x) ∂Measure.pi fun _ : V => ν,by
    have b := continuous_parametric_integral_of_continuous
      (μ := Measure.pi fun _ : V => ν) (average_cont V F) isCompact_univ
    simpa only [Measure.restrict_univ] using b⟩

variable {V : Finset (Axis → ℤ)} {F : C(Cell → G,ℂ)} {s : Finset Cell}

/-- The average depends on the same links. -/
theorem average_uses (u : ∀ x y, (∀ e ∈ s, x e = y e) → F x = F y) (x y : Cell → G)
    (h : ∀ e ∈ s, x e = y e) : average ν V F x = average ν V F y :=
  integral_congr_ae (Eventually.of_forall fun w => u _ _ fun e he => by
    simp only [regauge_apply,h e he])

/-- The average is gauge invariant when V contains the ends of all links that F uses. -/
theorem average_regauge [ν.IsHaarMeasure] (u : ∀ x y, (∀ e ∈ s, x e = y e) → F x = F y)
    (hV : ∀ e ∈ s, e.1 ∈ V ∧ e.1 + unit e.2 ∈ V) : GaugeInvariant (average ν V F) := by
  intro h x
  have : ν.IsMulRightInvariant := haar_right ν
  have a := integral_mul_right_eq_self (μ := Measure.pi fun _ : V => ν)
    (fun w => F (regauge (inside V w) x)) fun v => h v
  refine Eq.trans ?_ a
  refine integral_congr_ae (Eventually.of_forall fun w => u _ _ fun e he => ?_)
  obtain ⟨p,q⟩ := hV e he
  simp only [regauge_apply,inside,dite_eq_left p,dite_eq_left q,Pi.mul_apply]
  group

end

/-! ## The time step and the gauge -/

section
variable [Extra]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {P : Measure (Cell → G)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {vec : Half G →ₗ[ℂ] H} {T : H →L[ℂ] H}

namespace Realizes

/-- **One time step removes the dependence on the gauge.** In a gauge invariant state, T maps
the state of every local observable to the state of a gauge invariant local observable. -/
theorem averaged [IsProbabilityMeasure P] (r : Realizes P vec T)
    (inv : ∀ g, MeasurePreserving (regauge g) P P) (F : Half G) :
    ∃ E : Half G, GaugeInvariant E.1 ∧ T (vec F) = vec E := by
  classical
  obtain ⟨ν,_,_⟩ : ∃ ν : Measure G, ν.IsHaarMeasure ∧ IsProbabilityMeasure ν :=
    ⟨Measure.haarMeasure ⊤,inferInstance,⟨Measure.haarMeasure_self⟩⟩
  obtain ⟨s,up,u⟩ := F.2
  -- the links of the later copy, and their ends
  let s' := s.image fun e : Cell => (e.1 + Pi.single 0 1,e.2)
  have up' : ∀ e ∈ s', 1 ≤ e.1 0 := fun e he => by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    have := up i hi
    simp only [Pi.add_apply,Pi.single_eq_same]
    omega
  have u' : ∀ x y, (∀ e ∈ s', x e = y e) → (later F).1 x = (later F).1 y := fun x y q =>
    u _ _ fun e he => q _ (Finset.mem_image_of_mem _ he)
  let V := s'.image (fun e => e.1) ∪ s'.image fun e => e.1 + WilsonInfinite.unit e.2
  have hV : ∀ e ∈ s', e.1 ∈ V ∧ e.1 + WilsonInfinite.unit e.2 ∈ V := fun e he =>
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem (fun e : Cell => e.1) he),
      Finset.mem_union_right _ (Finset.mem_image_of_mem
        (fun e : Cell => e.1 + WilsonInfinite.unit e.2) he)⟩
  have late : ∀ v ∈ V, 1 ≤ v 0 := fun v hv => by
    rcases Finset.mem_union.mp hv with m|m
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp m
      exact up' e he
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp m
    have := up' e he
    simp only [Pi.add_apply,WilsonInfinite.unit,Pi.single_apply]
    split_ifs <;> omega
  let E : Half G := ⟨average ν V (later F).1,s',fun e he => zero_le_one.trans (up' e he),
    average_uses ν u'⟩
  refine ⟨E,average_regauge ν u' hV,?_⟩
  rw [r.step]
  refine r.dense.eq_of_inner_right ℂ fun K => ?_
  rw [r.pairing,r.pairing]
  obtain ⟨t,ut,k⟩ := K.2
  have c := reflect_cont (G := G)
  let f : C(Cell → G,ℂ) := ⟨fun x => conj (K.1 (reflect x)) * (later F).1 x,by fun_prop⟩
  -- each change of gauge at the later sites leaves the pairing alone
  have each (w : V → G) : ∫ x, conj (K.1 (reflect x)) *
      (later F).1 (regauge (inside V w) x) ∂P = ∫ x, f x ∂P := by
    refine Eq.trans ?_ (mean_comp (inv (inside V w)) f)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change _ = conj (K.1 (reflect (regauge (inside V w) x))) * _
    rw [k (reflect (regauge (inside V w) x)) (reflect x) fun e he =>
      reflect_inside late w x (ut e he)]
  have b : Continuous (Function.uncurry fun (x : Cell → G) (w : V → G) =>
      conj (K.1 (reflect x)) * (later F).1 (regauge (inside V w) x)) :=
    (Complex.continuous_conj.comp (K.1.continuous.comp (c.comp continuous_fst))).mul
      (average_cont V (later F).1)
  have swap := integral_integral_swap (μ := P) (ν := Measure.pi fun _ : V => ν)
    (b.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simp only [each,integral_const,probReal_univ,one_smul] at swap
  refine swap.symm.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  exact integral_const_mul _ _

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [BorelSpace G] in
/-- A bound for T on local observables of mean zero holds for all states off the vacuum. -/
theorem local_gap (r : Realizes P vec T) {q : ℝ}
    (g : ∀ F, ⟪vec one,vec F⟫_ℂ = 0 → ‖T (vec F)‖ ≤ q * ‖vec F‖) :
    ∀ ψ, ⟪vec one,ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ q * ‖ψ‖ := by
  let E (ψ : H) := ψ - ⟪vec one,ψ⟫_ℂ • vec one
  have c : Continuous E := by unfold E; fun_prop
  intro ψ o
  have a : ‖T (E ψ)‖ ≤ q * ‖E ψ‖ :=
    r.dense.induction_on (p := fun ψ => ‖T (E ψ)‖ ≤ q * ‖E ψ‖) ψ
      (isClosed_le (by fun_prop) (by fun_prop)) fun F => by
        have e : E (vec F) = vec (F - ⟪vec one,vec F⟫_ℂ • one) :=
          ((map_sub vec F _).trans (congrArg (vec F - ·) (map_smul vec _ _))).symm
        have k := r.excite_orth F
        change ⟪vec one,E (vec F)⟫_ℂ = 0 at k
        rw [e] at k ⊢
        exact g _ k
  have z : E ψ = ψ := by simp only [E,o,zero_smul,sub_zero]
  rwa [z] at a

/-- **The gap is decided by gauge invariant local observables.** The bound on T for their
states implies the same bound for all states off the vacuum. -/
theorem gauge_mass [IsProbabilityMeasure P] (r : Realizes P vec T)
    (inv : ∀ g, MeasurePreserving (regauge g) P P) {q : ℝ} (hq : 0 ≤ q) :
    (∀ ψ, ⟪vec one,ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ q * ‖ψ‖) ↔
      ∀ F, GaugeInvariant F.1 → ⟪vec one,vec F⟫_ℂ = 0 → ‖T (vec F)‖ ≤ q * ‖vec F‖ := by
  refine ⟨fun g F _ o => g _ o,fun g => r.local_gap fun F o => ?_⟩
  obtain ⟨E,i,e⟩ := r.averaged inv F
  have a := g E i (by rw [← e,← r.symm,r.fixed,o])
  rw [← e] at a
  have b : ‖T (vec F)‖ * ‖T (vec F)‖ ≤ q * ‖vec F‖ * ‖T (vec F)‖ := by
    have d := norm_inner_le_norm (𝕜 := ℂ) (vec F) (T (T (vec F)))
    rw [← r.symm,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at d
    rw [← pow_two]
    refine d.trans ((mul_le_mul_of_nonneg_left a (norm_nonneg _)).trans_eq ?_)
    ring
  rcases (norm_nonneg (T (vec F))).eq_or_lt with z|z
  · rw [← z]
    exact mul_nonneg hq (norm_nonneg _)
  exact le_of_mul_le_mul_right b z

/-- **For a positive time step the gap is decided by the first step of gauge invariant local
observables.** -/
theorem gauge_step [IsProbabilityMeasure P] (r : Realizes P vec T)
    (inv : ∀ g, MeasurePreserving (regauge g) P P) (p : T.IsPositive) {q : ℝ} (hq : 0 ≤ q) :
    (∀ ψ, ⟪vec one,ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ q * ‖ψ‖) ↔
      ∀ F, GaugeInvariant F.1 → (connected P F 1).re ≤ q * (connected P F 0).re := by
  refine ⟨fun g F _ => (r.gap_step p hq).mp g F,fun g => (r.gauge_mass inv hq).mpr
    fun F i o => ?_⟩
  have a (E : Half G) (i : GaugeInvariant E.1) (o : ⟪vec one,vec E⟫_ℂ = 0) :
      (⟪vec E,T (vec E)⟫_ℂ).re ≤ q * ‖vec E‖^2 := by
    have b := g E i
    have z : excite vec E = vec E := by rw [excite,o,zero_smul,sub_zero]
    rw [r.connected_excite,r.connected_excite,z,pow_one,pow_zero] at b
    refine b.trans_eq ?_
    change q * (⟪vec E,vec E⟫_ℂ).re = _
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  refine PositiveStep.one_step p hq (a F i o) ?_
  rw [r.step]
  refine a _ (fun g x => ?_) (by rw [← r.step,← r.symm,r.fixed,o])
  rw [later_apply,later_apply,shift_regauge,i]

end Realizes
end

/-! ## Limits of the periodic lattices, with time along any axis -/

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)} {a : Axis} {H : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {vec : HalfAlong G a →ₗ[ℂ] H} {T : H →L[ℂ] H}

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
theorem across_invariant (a : Axis) (F : Half G) :
    GaugeInvariant (across a F).1 ↔ GaugeInvariant F.1 := by
  refine ⟨fun i h x => ?_,across_regauge a⟩
  have k := i (fun v => h (v ∘ swap a)) (turn (swap a) x)
  rwa [← turn_regauge,across_apply,across_apply,turn_turn,turn_turn] at k

/-- **The lattice mass is the mass of the gauge invariant states**, at every real β and in
every direction. -/
theorem RealizesAlong.gauge_mass (r : RealizesAlong a P vec T) (h : Limit R ν β P) {q : ℝ}
    (hq : 0 ≤ q) : (∀ ψ, ⟪vec (oneAlong a),ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ q * ‖ψ‖) ↔
      ∀ F, GaugeInvariant F.1 → ⟪vec (oneAlong a),vec F⟫_ℂ = 0 →
        ‖T (vec F)‖ ≤ q * ‖vec F‖ := by
  have := h.prob
  refine ((r.here h).gauge_mass h.regauge hq).trans ⟨fun g F i o => ?_,fun g E i o => ?_⟩
  · obtain ⟨E,rfl⟩ := (across a).surjective F
    exact g E ((across_invariant a E).mp i) o
  exact g (across a E) (across_regauge a i) o

/-- **At every β ≥ 0 the lattice mass can be read off from one time step of gauge invariant
local observables.** It is at least -log q if and only if each of them loses the factor q
between the time separations 0 and 1. -/
theorem RealizesAlong.gauge_step [Nonempty N] (r : RealizesAlong a P vec T)
    (h : Limit R ν β P) (hb : 0 ≤ β) {q : ℝ} (hq : 0 ≤ q) :
    (∀ ψ, ⟪vec (oneAlong a),ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ q * ‖ψ‖) ↔ ∀ F, GaugeInvariant F.1 →
      (connectedAlong a P F 1).re ≤ q * (connectedAlong a P F 0).re := by
  have := h.prob
  refine ((r.here h).gauge_step h.regauge (r.positive h hb) hq).trans
    ⟨fun g F i => ?_,fun g E i => ?_⟩
  · obtain ⟨E,rfl⟩ := (across a).surjective F
    simpa only [connected_across h] using g E ((across_invariant a E).mp i)
  simpa only [connected_across h] using g (across a E) (across_regauge a i)

end
end
end Theory.WilsonVacuum
