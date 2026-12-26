import math.WilsonNull

/-!
# One time step loses no gauge invariant state

T is one step in time in an infinite-volume limit of lattice Yang–Mills theory with β > 0.
The representation of the gauge group is faithful. Then T ψ = 0 if and only if ψ is
orthogonal to the states of all gauge invariant local observables (`Realizes.kernel`). So T is
injective on the closed span of these states.

The proof turns one step into its inverse on observables. Let F be a gauge invariant
observable and let S contain the links one step above the spatial links of time 0 which F uses.

* Average F over the links of S. This does not change its state (`Realizes.renewed`), and the
  result E can be read off from links at times later than zero, once the plaquettes below S
  are trivial (`lift`, `lift_place`).
* The powers of `stack` have their peak where these plaquettes are trivial, because the
  representation is faithful. So the later observables E ∘ `lift`, multiplied by these powers
  and averaged over S, converge to E uniformly (`peak`).
* A null vector is orthogonal to each of them (`Realizes.null`), so to F.

Both hypotheses are needed. The statement is false at β = 0 for every group with more than one
element, and for the trivial representation at every β (`checks/CheckWilsonHamiltonian.lean`).
Nothing is said about the size of the spectrum of T near zero, and no bound on the mass follows.
-/

set_option autoImplicit false

namespace Theory.WilsonVacuum
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonPair (cost cost_cont)
open scoped InnerProductSpace ComplexConjugate
noncomputable section

/-! ## The peak -/

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N] [Nonempty N]
  (R : Colour G N)

open scoped ComplexOrder in
omit [Extra] in
/-- In a faithful unitary representation only the identity has normalized trace 1. -/
theorem trace_lt (faithful : Function.Injective R.ρ) {g : G} (h : g ≠ 1) : R.trace g < 1 := by
  refine lt_of_le_of_ne (abs_le.mp (R.bound g)).2 fun e => h (faithful ?_)
  have c : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have n : (R.ρ g).trace.re = Fintype.card N := (div_eq_one_iff_eq c).mp e
  have u : (R.ρ g).conjTranspose * R.ρ g = 1 := by
    rw [← R.unitary,← map_mul,inv_mul_cancel,map_one]
  rw [map_one]
  refine sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ?_)
  have k : (R.ρ g - 1).conjTranspose * (R.ρ g - 1) =
      1 - (R.ρ g).conjTranspose - (R.ρ g - 1) := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,sub_mul,mul_sub,mul_one,one_mul,u]
  rw [k,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_one,
    Matrix.trace_conjTranspose]
  refine Complex.ext ?_ ?_
  · simp only [Complex.sub_re,Complex.natCast_re,Complex.star_def,Complex.conj_re,n,
      Complex.zero_re]
    ring
  simp

/-- One plus the sum of 1 + Re tr / N over the entries of a tuple. -/
def crest (S : Finset Cell) (h : S → G) : ℝ := 1 + ∑ e, (1 + R.trace (h e))

omit [Nonempty N] in
theorem crest_cont (S : Finset Cell) : Continuous (crest R S) :=
  continuous_const.add (continuous_finsetSum _ fun e _ =>
    continuous_const.add (R.cont_trace.comp (continuous_apply e)))

theorem crest_pos (S : Finset Cell) (h : S → G) : 0 < crest R S h :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun e _ => by
    linarith only [(abs_le.mp (R.bound (h e))).1])

/-- The sum is largest at the identity and nowhere else. -/
theorem crest_lt (faithful : Function.Injective R.ρ) (S : Finset Cell) {h : S → G} (k : h ≠ 1) :
    crest R S h < crest R S 1 := by
  obtain ⟨e,he⟩ := Function.ne_iff.mp k
  refine add_lt_add_of_le_of_lt le_rfl (Finset.sum_lt_sum (fun i _ => ?_)
    ⟨e,Finset.mem_univ e,?_⟩)
  · rw [Pi.one_apply,R.identity]
    exact add_le_add_right (abs_le.mp (R.bound (h i))).2 1
  rw [Pi.one_apply,R.identity]
  exact add_lt_add_right (trace_lt R faithful he) 1

variable [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

omit [IsProbabilityMeasure ν] in
/-- Averages with large powers of `crest` converge uniformly to the value at the identity. -/
theorem peak (faithful : Function.Injective R.ρ) (S : Finset Cell) {X : Type}
    [TopologicalSpace X] [CompactSpace X] (g : C((S → G) × X,ℂ)) :
    Tendsto (fun n : ℕ => (∫ h, crest R S h ^ n ∂Measure.pi fun _ : S => ν)⁻¹ •
      ∫ h, crest R S h ^ n • g.curry h ∂Measure.pi fun _ : S => ν) atTop (𝓝 (g.curry 1)) := by
  have := TopologicalSpace.metrizableSpace_of_t3_secondCountable (S → G)
  have a := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
    (μ := Measure.pi fun _ : S => ν) (isCompact_univ (X := S → G)) (crest_cont R S).continuousOn
    (fun h _ k => crest_lt R faithful S k) (fun h _ => (crest_pos R S h).le)
    (crest_pos R S 1) (by simp) g.curry.continuous.continuousOn
  simpa only [Measure.restrict_univ] using a

omit [T2Space G] [Nonempty N] [ν.IsHaarMeasure] in
theorem curry_mean (S : Finset Cell) {X : Type} [TopologicalSpace X] [CompactSpace X]
    (g : C((S → G) × X,ℂ)) (n : ℕ) (x : X) :
    (∫ h, crest R S h ^ n • g.curry h ∂Measure.pi fun _ : S => ν) x =
      ∫ h, crest R S h ^ n • g (h,x) ∂Measure.pi fun _ : S => ν := by
  have c := crest_cont R S
  have i : Integrable (fun h => crest R S h ^ n • g.curry h) (Measure.pi fun _ : S => ν) :=
    ((c.pow n).smul g.curry.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact ((ContinuousMap.evalCLM ℝ x).integral_comp_comm i).symm

end

/-! ## Reading time 0 at time 1 -/

section
variable [Extra]
variable {G : Type} [Group G]

/-- In the gauge in which the time links between the times 0 and 1 are trivial, and with
trivial plaquettes between these times, the links of time 0 are copies of those of time 1.
This is the configuration with these values. -/
def lift (x : Cell → G) : Cell → G := fun e =>
  if 1 ≤ e.1 0 then x e else if e.2 = 0 then 1 else x (e.1 + unit 0,e.2)

theorem lift_cont [TopologicalSpace G] : Continuous (lift (G := G)) := by
  refine continuous_pi fun e => ?_
  unfold lift
  split_ifs
  · exact continuous_apply _
  · exact continuous_const
  exact continuous_apply _

/-- The spatial links of time 0 below S, carried to time 1 along the time links. -/
def carried (S : Finset Cell) (x : Cell → G) : S → G := fun e =>
  (x (e.1.1 - unit 0,0))⁻¹ * x (e.1.1 - unit 0,e.1.2) * x (e.1.1 - unit 0 + unit e.1.2,0)

theorem carried_cont [TopologicalSpace G] [IsTopologicalGroup G] (S : Finset Cell) :
    Continuous (carried (G := G) S) := by
  refine continuous_pi fun e => ?_
  unfold carried
  fun_prop

/-- The links from which the later observables are read. Links of time 0 are either time
links, or they lie below S. -/
def Fine (S : Finset Cell) (e : Cell) : Prop :=
  1 ≤ e.1 0 ∨ e.1 0 = 0 ∧ (e.2 = 0 ∨ (e.1 + unit 0,e.2) ∈ S)

theorem Fine.time {S : Finset Cell} {e : Cell} (h : Fine S e) : 0 ≤ e.1 0 := by
  rcases h with h|h
  · omega
  exact h.1.ge

variable {S : Finset Cell} (hS : ∀ e ∈ S, e.1 0 = 1 ∧ e.2 ≠ 0)
include hS

/-- All plaquettes around S have only such links. -/
theorem fine_around {e : Cell} (he : e ∈ S) {p : (Axis → ℤ) × Plane}
    (hp : p ∈ around unit e) {i : Cell} (hi : i ∈ (grid unit).links p) : Fine S i := by
  have m := (mem_around unit e p).mp hp
  obtain ⟨t,j⟩ := hS e he
  obtain ⟨v,⟨⟨a,b⟩,l⟩⟩ := p
  change a < b at l
  have b0 : b ≠ 0 := fun z => by simp [z] at l
  have s (w : Axis → ℤ) {k : Axis} (hk : k ≠ 0) : (w + unit k) 0 = w 0 := by
    simp [unit,hk.symm]
  have o (w : Axis → ℤ) : (w + unit 0) 0 = w 0 + 1 := by simp [unit]
  simp only [Sides.links,grid,Finset.mem_insert,Finset.mem_singleton] at m hi
  by_cases a0 : a = 0
  · subst a0
    rcases m with rfl|rfl|rfl|rfl
    · exact (j rfl).elim
    · have z : v 0 = 0 := by
        change (v + unit 0) 0 = 1 at t
        rw [o] at t
        omega
      rcases hi with rfl|rfl|rfl|rfl
      · exact .inr ⟨z,.inl rfl⟩
      · exact .inl t.ge
      · exact .inr ⟨(s v b0).trans z,.inl rfl⟩
      · exact .inr ⟨z,.inr he⟩
    · exact (j rfl).elim
    · change v 0 = 1 at t
      refine .inl ?_
      rcases hi with rfl|rfl|rfl|rfl
      · exact t.ge
      · change 1 ≤ (v + unit 0) 0
        rw [o]
        omega
      · exact ((s v b0).trans t).ge
      · exact t.ge
  have z : v 0 = 1 := by
    rcases m with rfl|rfl|rfl|rfl
    · exact t
    · exact (s v a0).symm.trans t
    · exact (s v b0).symm.trans t
    · exact t
  refine .inl ?_
  rcases hi with rfl|rfl|rfl|rfl
  · exact z.ge
  · exact ((s v a0).trans z).ge
  · exact ((s v b0).trans z).ge
  · exact z.ge

theorem away_time (v : Axis → ℤ) : ((v,0) : Cell) ∉ S := fun h => (hS _ h).2 rfl

theorem away_zero {v : Axis → ℤ} (h : v 0 = 0) (j : Axis) : ((v,j) : Cell) ∉ S := fun k => by
  have a : v 0 = 1 := (hS _ k).1
  omega

/-- With the links of S equal to the carried ones times h, the plaquettes below S are
conjugate to the entries of h. -/
theorem panel_carried (h : S → G) (x : Cell → G) (e : S) : ∃ u : G,
    panel e.1 (place S (carried S x * h) x) = u * h e * u⁻¹ := by
  have z : (e.1.1 - unit 0) 0 = 0 := by simp [unit,(hS e.1 e.2).1]
  refine ⟨x (e.1.1 - unit 0,e.1.2) * x (e.1.1 - unit 0 + unit e.1.2,0),?_⟩
  rw [panel,place_here,place_away _ _ (away_time hS _),place_away _ _ (away_time hS _),
    place_away _ _ (away_zero hS z _),Pi.mul_apply,carried]
  group

theorem stack_carried {N : Type} [TopologicalSpace G] [Fintype N] [DecidableEq N]
    (R : Colour G N) (h : S → G) (x : Cell → G) :
    stack R S (place S (carried S x * h) x) = crest R S h := by
  refine congrArg (1 + ·) ((Finset.sum_coe_sort S _).symm.trans
    (Finset.sum_congr rfl fun e _ => ?_))
  obtain ⟨u,hu⟩ := panel_carried hS h x e
  rw [hu,R.invariant]

/-- **Reading an observable at time 1.** Let the links of S be the carried ones. Then a gauge
invariant observable of these links does not notice `lift`. -/
theorem lift_place [TopologicalSpace G] {E : C(Cell → G,ℂ)} (inv : GaugeInvariant E)
    {t : Finset Cell} (u : ∀ x y : Cell → G, (∀ e ∈ t, x e = y e) → E x = E y)
    (fine : ∀ e ∈ t, Fine S e) (x : Cell → G) :
    E (lift (place S (carried S x) x)) = E (place S (carried S x) x) := by
  let z := place S (carried S x) x
  change E (lift z) = E z
  -- the change of gauge which makes the time links at time 0 trivial
  let g : (Axis → ℤ) → G := fun v => if v 0 = 0 then (z (v,0))⁻¹ else 1
  rw [← inv g z]
  refine u _ _ fun e he => ?_
  rw [regauge_apply]
  rcases fine e he with h|⟨h,k⟩
  · have a : e.1 0 ≠ 0 := by omega
    have b : (e.1 + unit e.2) 0 ≠ 0 := by
      simp only [Pi.add_apply,unit,Pi.single_apply]
      split_ifs <;> omega
    simp only [lift,ite_eq_left h,g,ite_eq_right a,ite_eq_right b,one_mul,inv_one,mul_one]
  have l : ¬ 1 ≤ e.1 0 := by omega
  by_cases j : e.2 = 0
  · have b : (e.1 + unit e.2) 0 ≠ 0 := by simp [j,unit,h]
    have c : e = (e.1,0) := Prod.ext rfl j
    simp only [lift,ite_eq_right l,ite_eq_left j,g,ite_eq_left h,ite_eq_right b,inv_one,mul_one]
    rw [← c,inv_mul_cancel]
  have m := k.resolve_left j
  have b : (e.1 + unit e.2) 0 = 0 := by simp [unit,Ne.symm j,h]
  simp only [lift,ite_eq_right l,ite_eq_right j,g,ite_eq_left h,ite_eq_left b,inv_inv]
  have c := place_here (carried S x) x ⟨_,m⟩
  change z (e.1 + unit 0,e.2) = _ at c
  rw [c,carried,add_sub_cancel_right]
  have w (v : Axis → ℤ) : z (v,0) = x (v,0) := place_away _ _ (away_time hS v)
  have y : z e = x e := place_away _ _ (away_zero hS h e.2)
  rw [w,w,y]

end

/-! ## Averages and the gauge -/

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] (R : Colour G N) (β : ℝ) (ν : Measure G) [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure] {S : Finset Cell} {B : Finset ((Axis → ℤ) × Plane)}

/-- The average over the links of S keeps gauge invariance. -/
theorem renew_regauge {F : C(Cell → G,ℂ)} (i : GaugeInvariant F) :
    GaugeInvariant (renew R β ν S B F) := by
  intro k x
  have : ν.IsMulRightInvariant := haar_right ν
  let a : S → G := fun e => k e.1.1
  let b : S → G := fun e => (k (e.1.1 + WilsonInfinite.unit e.1.2))⁻¹
  let f (g : S → G) : ℂ := Real.exp (load R β B (regauge k x) -
    load R β B (place S g (regauge k x))) • F (place S g (regauge k x))
  have p (g : S → G) : place S (a * (g * b)) (regauge k x) = regauge k (place S g x) := by
    funext e
    by_cases h : e ∈ S <;> simp [place,regauge_apply,h,a,b,mul_assoc]
  have l := integral_mul_left_eq_self (μ := Measure.pi fun _ : S => ν) f a
  have r := integral_mul_right_eq_self (μ := Measure.pi fun _ : S => ν) (fun g => f (a * g)) b
  rw [renew_apply,renew_apply]
  refine (l.symm.trans r.symm).trans (integral_congr_ae (Eventually.of_forall fun g => ?_))
  change f (a * (g * b)) = _
  simp only [f,p,load_regauge]
  rw [i]

end

/-! ## The kernel of the time step -/

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {vec : Half G →ₗ[ℂ] H} {T : H →L[ℂ] H}

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [BorelSpace G] in
/-- Uniform convergence of observables gives convergence of their states. -/
theorem Realizes.tendsto_vec (r : Realizes P vec T) (p : IsProbabilityMeasure P) {K : ℕ → Half G}
    {E : Half G} (h : Tendsto (fun n => (K n).1) atTop (𝓝 E.1)) :
    Tendsto (fun n => vec (K n)) atTop (𝓝 (vec E)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) (tendsto_iff_norm_sub_tendsto_zero.mp h))
  rw [← map_sub]
  refine r.bound p (K n - E) (norm_nonneg ((K n).1 - E.1)) fun x => ?_
  exact ((K n).1 - E.1).norm_coe_le_norm x

/-- **A null vector of the time step is orthogonal to every gauge invariant local
observable.** -/
theorem Realizes.orthogonal (r : Realizes P vec T) (h : Limit R ν β P) (hb : 0 < β)
    (faithful : Function.Injective R.ρ) {ψ : H} (z : T ψ = 0) (F : Half G)
    (i : GaugeInvariant F.1) : ⟪ψ,vec F⟫_ℂ = 0 := by
  classical
  have p := h.prob
  obtain ⟨s,up,u⟩ := F.2
  -- the links above the spatial links of time 0, and the plaquettes around them
  let S : Finset Cell := (s.filter fun e => e.1 0 = 0 ∧ e.2 ≠ 0).image
    fun e => (e.1 + WilsonInfinite.unit 0,e.2)
  have hS : ∀ e ∈ S, e.1 0 = 1 ∧ e.2 ≠ 0 := fun e he => by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨_,a,b⟩ := Finset.mem_filter.mp hj
    exact ⟨by simp [WilsonInfinite.unit,a],b⟩
  let B := S.biUnion (around WilsonInfinite.unit)
  have hB : ∀ e ∈ S, around WilsonInfinite.unit e ⊆ B := fun e he =>
    Finset.subset_biUnion_of_mem _ he
  have late : ∀ e ∈ S, 1 ≤ e.1 0 := fun e he => (hS e he).1.ge
  let t := s ∪ B.biUnion (grid WilsonInfinite.unit).links
  have ft : ∀ e ∈ t, Fine S e := fun e he => by
    rcases Finset.mem_union.mp he with m|m
    · have a := up e m
      by_cases a0 : e.1 0 = 0
      · by_cases j : e.2 = 0
        · exact .inr ⟨a0,.inl j⟩
        exact .inr ⟨a0,.inr (Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨m,a0,j⟩,rfl⟩)⟩
      exact .inl (by omega)
    obtain ⟨q,hq,hi⟩ := Finset.mem_biUnion.mp m
    obtain ⟨j,hj,hq⟩ := Finset.mem_biUnion.mp hq
    exact fine_around hS hj hq hi
  -- the average over S
  let E : Half G := ⟨renew R β ν S B F.1,t,fun e he => (ft e he).time,
    fun x y q => renew_uses R β ν u q⟩
  have vE : vec E = vec F := r.renewed h hB late F E fun _ => rfl
  have iE : GaugeInvariant E.1 := renew_regauge R β ν i
  have uE := fun x y : Cell → G => fun q : ∀ e ∈ t, x e = y e =>
    show E.1 x = E.1 y from renew_uses R β ν u q
  have cl := lift_cont (G := G)
  have cs := shift_cont (G := G) (Pi.single 0 (-1))
  -- the same observable, read at times later than zero and moved back by one step
  let A : Half G := ⟨⟨fun x => E.1 (lift (shift (Pi.single 0 (-1)) x)),by fun_prop⟩,
    t.image fun e => if 1 ≤ e.1 0 then (e.1 + Pi.single 0 (-1),e.2) else e,fun e he => by
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
      have a := (ft j hj).time
      split_ifs with b
      · simp only [Pi.add_apply,Pi.single_eq_same]
        omega
      exact a,fun x y q => uE _ _ fun e he => by
      have a := q _ (Finset.mem_image_of_mem _ he)
      simp only [lift]
      split_ifs with b c
      · rw [ite_eq_left b] at a
        exact a
      · rfl
      rw [ite_eq_right b] at a
      have k : e.1 + WilsonInfinite.unit 0 + Pi.single 0 (-1) = e.1 := by
        simp [WilsonInfinite.unit,add_assoc,← Pi.single_add]
      simp only [shift,k]
      exact a⟩
  have hA (x : Cell → G) : A.1 (shift (Pi.single 0 1) x) = E.1 (lift x) := by
    refine congrArg (fun y => E.1 (lift y)) (funext fun e => ?_)
    simp [shift,add_assoc,← Pi.single_add]
  -- its products with the weights
  have ut (n : ℕ) (x y : Cell → G) (q : ∀ e ∈ t, x e = y e) :
      summand R β S n x = summand R β S n y := by
    have a : stack R S x = stack R S y := by
      refine congrArg (1 + ·) (Finset.sum_congr rfl fun e he => ?_)
      have m : under e ∈ around WilsonInfinite.unit e := (mem_around _ _ _).mpr (by
        have k : e = ((under e).1 + WilsonInfinite.unit 0,(under e).2.val.2) :=
          Prod.ext (sub_add_cancel _ _).symm (ite_eq_right (hS e he).2).symm
        rw [Sides.links,Finset.mem_insert,Finset.mem_insert]
        exact .inr (.inl k))
      rw [← under_face (hS e he).2,← under_face (hS e he).2,face_local _ _ fun j hj =>
        q j (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨under e,Finset.mem_biUnion.mpr ⟨e,he,m⟩,hj⟩))]
    change stack R S x ^ n * Real.exp (-β * stack R S x) = _
    rw [a]
    rfl
  let t' := t ∪ t.image fun e => (e.1 + WilsonInfinite.unit 0,e.2)
  have ht' : ∀ e ∈ t', 0 ≤ e.1 0 := fun e he => by
    rcases Finset.mem_union.mp he with m|m
    · exact (ft e m).time
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp m
    have := (ft j hj).time
    simp only [Pi.add_apply,WilsonInfinite.unit,Pi.single_eq_same]
    omega
  have uW (n : ℕ) (x y : Cell → G) (q : ∀ e ∈ t', x e = y e) :
      (summand R β S n x : ℂ) * E.1 (lift x) = (summand R β S n y : ℂ) * E.1 (lift y) := by
    rw [ut n x y fun e he => q e (Finset.mem_union_left _ he),uE (lift x) (lift y) fun e he => by
      simp only [lift]
      split_ifs
      · exact q e (Finset.mem_union_left _ he)
      · rfl
      exact q _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))]
  let W (n : ℕ) : Half G :=
    ⟨⟨fun x => (summand R β S n x : ℂ) * E.1 (lift x),by fun_prop⟩,t',ht',uW n⟩
  have zW (n : ℕ) : ⟪ψ,vec (W n)⟫_ℂ = 0 := r.null h hb hS n z A (W n) fun x => by
    rw [hA]
    rfl
  -- averaged over S they are integrals with the powers of `crest`
  let V (n : ℕ) : Half G := ⟨renew R β ν S B (W n).1,t' ∪ B.biUnion
    (grid WilsonInfinite.unit).links,fun e he => (Finset.mem_union.mp he).elim (ht' e)
      fun m => (ft e (Finset.mem_union_right _ m)).time,
    fun x y q => renew_uses R β ν (uW n) q⟩
  have vV (n : ℕ) : vec (V n) = vec (W n) := r.renewed h hB late (W n) (V n) fun _ => rfl
  have cc := carried_cont (G := G) S
  have cp := place_cont (G := G) S
  have cd := load_cont R β B
  have cr := crest_cont R S
  have move : Continuous fun q : (S → G) × (Cell → G) => place S (carried S q.2 * q.1) q.2 :=
    cp.comp (continuous_snd.prodMk ((cc.comp continuous_snd).mul continuous_fst))
  let g : C((S → G) × (Cell → G),ℂ) := ⟨fun q => Real.exp (load R β B q.2 -
    load R β B (place S (carried S q.2 * q.1) q.2)) • ((Real.exp (-β * crest R S q.1) : ℂ) *
      E.1 (lift (place S (carried S q.2 * q.1) q.2))),by fun_prop⟩
  have hV (n : ℕ) : (V n).1 =
      ∫ y, crest R S y ^ n • g.curry y ∂Measure.pi fun _ : S => ν := by
    ext x
    rw [curry_mean]
    have a := integral_mul_left_eq_self (μ := Measure.pi fun _ : S => ν)
      (fun y => Real.exp (load R β B x - load R β B (place S y x)) • (W n).1 (place S y x))
      (carried S x)
    refine Eq.trans a.symm (integral_congr_ae (Eventually.of_forall fun y => ?_))
    change Real.exp _ • (((stack R S _ ^ n * Real.exp (-β * stack R S _) : ℝ) : ℂ) * _) =
      crest R S y ^ n • (Real.exp _ • ((Real.exp (-β * crest R S y) : ℂ) * _))
    rw [stack_carried hS]
    simp only [Complex.real_smul]
    push_cast
    ring
  -- at the peak the value is that of E
  have top : g.curry 1 = (Real.exp (-β * crest R S 1) : ℂ) • E.1 := by
    ext x
    change Real.exp (load R β B x - load R β B (place S (carried S x * 1) x)) •
      ((Real.exp (-β * crest R S 1) : ℂ) * E.1 (lift (place S (carried S x * 1) x))) =
        (Real.exp (-β * crest R S 1) : ℂ) * E.1 x
    rw [mul_one,lift_place hS iE uE ft,← mul_smul_comm]
    exact congrArg _ (renew_place R β ν F.1 (carried S x) x)
  let c (n : ℕ) : ℝ := (∫ y, crest R S y ^ n ∂Measure.pi fun _ : S => ν)⁻¹
  have lim : Tendsto (fun n => vec ((c n : ℂ) • V n)) atTop
      (𝓝 (vec ((Real.exp (-β * crest R S 1) : ℂ) • E))) := by
    refine r.tendsto_vec p ?_
    have a := peak R ν faithful S g
    rw [top] at a
    refine a.congr fun n => ?_
    change c n • _ = (c n : ℂ) • (V n).1
    rw [hV]
    ext x
    exact (Complex.coe_smul _ _).symm
  have zero : ⟪ψ,vec ((Real.exp (-β * crest R S 1) : ℂ) • E)⟫_ℂ = 0 := by
    refine tendsto_nhds_unique ((continuous_const.inner continuous_id).tendsto _ |>.comp lim)
      (tendsto_const_nhds.congr fun n => ?_)
    change 0 = ⟪ψ,vec ((c n : ℂ) • V n)⟫_ℂ
    rw [map_smul,inner_smul_right,vV,zW,mul_zero]
  rw [map_smul,inner_smul_right,vE] at zero
  exact (mul_eq_zero.mp zero).resolve_left (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')

/-- **The kernel of one step in time.** In every infinite-volume limit with β > 0, for a
faithful representation, T ψ = 0 if and only if ψ is orthogonal to the states of all gauge
invariant local observables. -/
theorem Realizes.kernel (r : Realizes P vec T) (h : Limit R ν β P) (hb : 0 < β)
    (faithful : Function.Injective R.ρ) (ψ : H) :
    T ψ = 0 ↔ ∀ F, GaugeInvariant F.1 → ⟪vec F,ψ⟫_ℂ = 0 := by
  have := h.prob
  refine ⟨fun z F i => inner_eq_zero_symm.mp (r.orthogonal h hb faithful z F i),fun o => ?_⟩
  refine r.dense.eq_zero_of_inner_right ℂ fun F => ?_
  obtain ⟨E,i,e⟩ := r.averaged h.regauge F
  rw [← r.symm,e,o E i]

end
end
end Theory.WilsonVacuum
