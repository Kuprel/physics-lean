import math.WilsonTrial

/-!
# The transport of the trial state

A tour goes from the corner along the mast of h, along a route of a loom to the site k, and back
along the mast of k. The pairing of the trial state with its transport is the mean over pairs of
tours in neighbouring time slices (`trial_inner`).
-/

set_option autoImplicit false

namespace Theory.WilsonLoom
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonInfinite
open Theory.WilsonLocal hiding moved
open Theory.WilsonVacuum hiding Half
open Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonCloud Theory.WilsonFrames
open Theory.WilsonWords Theory.WilsonRail Theory.WilsonPathStep Theory.WilsonTension
open Theory.WilsonStrongCoupling Theory.WilsonCharge Theory.WilsonFar
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

section
variable [Extra] {G Λ Ω N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
  [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] [Fintype Ω] [Nonempty Ω] {r : ℕ}
  (T : Loom G Λ Ω r) (mast : Λ → List Step)

/-- From the corner along the mast of h, along a route to the site k, and back along its mast. -/
def Loom.tour (h k : Λ) (ω : Ω) (z : Cell → G) : G :=
  hol (mast h) z * hol (T.way h k ω) z * (hol (mast k) (shift (ahead r) z))⁻¹

variable {mast}

omit [Extra] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
theorem inner_sand (a b w v : G) : ⟪ofMat (R.ρ a),sand (R.ρ w) (R.ρ v) (ofMat (R.ρ b))⟫_ℝ =
    Fintype.card N * R.trace (w * b * v⁻¹ * a⁻¹) := by
  have e : sand (R.ρ w) (R.ρ v) (ofMat (R.ρ b)) = ofMat (R.ρ (w * b * v⁻¹)) := by
    have k : R.ρ (w * b * v⁻¹) = R.ρ w * R.ρ b * (R.ρ v)ᴴ := by rw [map_mul,map_mul,R.unitary]
    rw [sand_apply,toMat_ofMat,k]
  rw [e]
  exact rho_inner R _ _

omit [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] [Fintype Ω] [Nonempty Ω] in
omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
/-- One pair of routes compares two tours in neighbouring time slices. -/
theorem Loom.crew_inner (h h' k k' : Λ) (ω ω' : Ω) (z : Cell → G) :
    ⟪ofMat (R.ρ (crew mast h h' z)),sand (R.ρ (hol (T.way h k ω) z))
      (R.ρ (hol (T.way h' k' ω') (shift (unit 0) z)))
        (ofMat (R.ρ (crew mast k k' (shift (ahead r) z))))⟫_ℝ =
      Fintype.card N * R.trace (T.tour mast h k ω z * (T.tour mast h' k' ω' (shift (unit 0) z))⁻¹) := by
  rw [inner_sand]
  refine congrArg _ ?_
  have e : shift (ahead r) (shift (unit 0) z) = shift (unit 0) (shift (ahead r) z) := by
    rw [shift_shift,shift_shift,add_comm]
  rw [Loom.tour,Loom.tour,e,crew,crew]
  have c := R.cyclic (hol (T.way h k ω) z * ((hol (mast k) (shift (ahead r) z))⁻¹ *
    hol (mast k') (shift (unit 0) (shift (ahead r) z))) *
      (hol (T.way h' k' ω') (shift (unit 0) z))⁻¹ * (hol (mast h') (shift (unit 0) z))⁻¹)
        (hol (mast h) z)
  refine Eq.trans (congrArg R.trace ?_) (c.trans (congrArg R.trace ?_)) <;> group

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] [Fintype
  Ω] [Nonempty Ω] in
theorem Loom.way_down (h k : Λ) (ω : Ω) (z : Cell → G) :
    hol (T.way h k ω) (shift (unit 0) (fold z)) = hol (T.way h k ω) z := by
  refine hol_congr fun a ha => ?_
  obtain ⟨t,n,_,_⟩ := T.flat h k ω a ha
  change fold z (a.1.1 + unit 0,a.1.2) = z a.1
  have e : opp (a.1.1 + unit 0,a.1.2) = a.1 := by
    refine Prod.ext (funext fun b => ?_) rfl
    by_cases q : b = 0
    · subst q
      simp [opp,t,unit]
    simp [opp,q,unit]
  change z (opp (a.1.1 + unit 0,a.1.2)) = _
  rw [e]

omit [Nonempty Λ] [Nonempty Ω] in
omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  in
/-- The mean of the transport of the trial state is a mean over pairs of routes. -/
theorem Loom.trial_inner (z : Cell → G) : ⟪trial mast R z,T.pull R (trial mast R) z⟫_ℝ =
    ∑ h, ∑ h', ∑ k, ∑ k', ∑ ω, ∑ ω', share Λ Ω * share Λ Ω * (Fintype.card N *
      R.trace (T.tour mast h k ω z * (T.tour mast h' k' ω' (shift (unit 0) z))⁻¹)) := by
  have p : T.pull R (trial mast R) z = sand (T.block (look R T.spot (fold z)))
      (T.block (look R T.spot z)) (trial mast R (shift (ahead r) z)) := rfl
  rw [p,inner_parts]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
  rw [part_sand,inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [T.cut_look,T.cut_look,sand_sums,inner_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  rw [inner_smul_right,T.way_down,part_trial,part_trial,T.crew_inner]

/-! ## The energy of the trial state -/

section
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {Q : Measure X} [IsProbabilityMeasure Q]

variable (Q) in
/-- The function f is continuous and its mean is at least c. -/
def Least (f : X → ℝ) (c : ℝ) : Prop := Continuous f ∧ c ≤ ∫ z, f z ∂Q

omit [Extra] in
theorem Least.sum {I : Type} [Fintype I] {f : I → X → ℝ} {c : ℝ} (h : ∀ i, Least Q (f i) c) :
    Least Q (fun z => ∑ i, f i z) (Fintype.card I * c) := by
  refine ⟨continuous_finsetSum _ fun i _ => (h i).1,?_⟩
  change _ ≤ ∫ z, ∑ i, f i z ∂Q
  rw [integral_finsetSum _ fun i _ => real_int (h i).1]
  have k := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (h i).2
  rwa [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at k

omit [Extra] in
omit [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure Q] in
theorem Least.mul {f : X → ℝ} {c a : ℝ} (h : Least Q f c) (ha : 0 ≤ a) :
    Least Q (fun z => a * f z) (a * c) :=
  ⟨continuous_const.mul h.1,by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.2 ha⟩

end

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] [Fintype Ω] [Nonempty Ω] in
theorem Loom.tour_cont (h k : Λ) (ω : Ω) : Continuous (T.tour (G := G) mast h k ω) :=
  ((hol_cont _).mul (hol_cont _)).mul ((hol_cont _).comp (shift_cont _)).inv

omit [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] [Fintype Ω] [Nonempty Ω] in
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem Loom.tour_covers {o : Axis → ℤ} (route : ∀ h, Route o (mast h) (T.site h)) (h k : Λ) (ω : Ω) :
    Covers (T.tour (G := G) mast h k ω) o (o + ahead r) := by
  have a : Covers (hol (G := G) (mast h)) o (T.site h) := fun g x => (route h).gauge g x
  have b : Covers (hol (G := G) (T.way h k ω)) (T.site h) (T.site k + ahead r) :=
    fun g x => (T.route h k ω).gauge g x
  have c : Covers (hol (G := G) (mast k)) o (T.site k) := fun g x => (route k).gauge g x
  exact (a.mul b).mul (c.shift (ahead r)).inv

omit [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] [Fintype Ω] [Nonempty Ω] in
/-- Two tours in neighbouring time slices are close to each other. -/
theorem Loom.tour_far (l : Limit R ν β P) (hβ : 0 ≤ β) (hr : 1 ≤ r) {o : Axis → ℤ}
    (route : ∀ h, Route o (mast h) (T.site h)) {d : ℝ}
    (near : ∀ h k ω, far R P (T.tour mast h k ω) (path 1 o r) ≤ d) (h h' k k' : Λ) (ω ω' : Ω) :
    far R (P.map axial) (T.tour mast h k ω) (fun z => T.tour mast h' k' ω' (shift (unit 0) z)) ≤
      2*d + √(2*Fintype.card N) * √(lack R P r r) := by
  have := l.prob
  have := l.axial_prob
  have cA := T.tour_cont (G := G) (mast := mast)
  have cS : Continuous (path (G := G) 1 o r) := path_cont 1 o r
  have cu := shift_cont (G := G) (unit 0)
  have vS : Covers (path (G := G) 1 o r) o (o + ahead r) := fun g x => path_regauge 1 o r g x
  have a1 : far R (P.map axial) (T.tour mast h k ω) (path 1 o r) ≤ d :=
    (far_axial (T.tour_covers route h k ω) vS (cA h k ω) cS).trans_le (near h k ω)
  have a2 := far_ladder l hβ o hr
  have a3 : far R (P.map axial) (fun z => path 1 o r (shift (unit 0) z))
      (fun z => T.tour mast h' k' ω' (shift (unit 0) z)) ≤ d := by
    rw [far_axial (vS.shift (unit 0)) ((T.tour_covers route h' k' ω').shift (unit 0)) (cS.comp cu)
      ((cA h' k' ω').comp cu),far_shift l (unit 0) cS (cA h' k' ω'),far_symm]
    exact near h' k' ω'
  have t2 : far R (P.map axial) (path 1 o r) (fun z => T.tour mast h' k' ω' (shift (unit 0) z)) ≤
      far R (P.map axial) (path 1 o r) (fun z => path 1 o r (shift (unit 0) z)) + _ :=
    far_tri cS (cS.comp cu) ((cA h' k' ω').comp cu)
  refine (far_tri (cA h k ω) cS ((cA h' k' ω').comp cu)).trans ((add_le_add a1
    (t2.trans (add_le_add a2 a3))).trans_eq ?_)
  ring

omit [IsTopologicalGroup G] [T2Space G] in
/-- The mean of the trace of a ratio is large if the distance is small. -/
theorem trace_least [IsProbabilityMeasure P] {F K : (Cell → G) → G} (cF : Continuous F)
    (cK : Continuous K) {d : ℝ} (h : far R P F K ≤ d) (hd : d^2 ≤ Fintype.card N/2) :
    Least P (fun z => Fintype.card N * R.trace (F z * (K z)⁻¹)) (3/4*Fintype.card N) := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have e (z : Cell → G) : Fintype.card N * R.trace (F z * (K z)⁻¹) =
      Fintype.card N - 1/2 * ‖R.ρ (F z) - R.ρ (K z)‖^2 := by
    have c := cost_norm R (F z) (K z)
    rw [eq_div_iff (by positivity)] at c
    linarith only [c]
  have cn : Continuous fun z => ‖R.ρ (F z) - R.ρ (K z)‖^2 :=
    ((R.cont.comp cF).sub (R.cont.comp cK)).norm.pow 2
  simp only [e]
  refine ⟨continuous_const.sub (continuous_const.mul cn),?_⟩
  have i : Integrable (fun z => 1/2 * ‖R.ρ (F z) - R.ρ (K z)‖^2) P :=
    cont_int (continuous_const.mul cn)
  change _ ≤ ∫ z, ((Fintype.card N : ℝ) - 1/2 * ‖R.ρ (F z) - R.ρ (K z)‖^2) ∂P
  rw [integral_sub (integrable_const _) i,integral_const,probReal_univ,one_smul,integral_const_mul]
  have f0 : 0 ≤ far R P F K := Real.sqrt_nonneg _
  have s : ∫ z, ‖R.ρ (F z) - R.ρ (K z)‖^2 ∂P = far R P F K ^ 2 :=
    (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
  rw [s]
  have q := pow_le_pow_left₀ f0 h 2
  linarith only [q,hd]

/-- **The transport almost keeps the trial state.** -/
theorem Loom.trial_energy (l : Limit R ν β P) [IsProbabilityMeasure P] (hβ : 0 ≤ β) (hr : 1 ≤ r)
    (flat : Upright mast) {o : Axis → ℤ} (route : ∀ h, Route o (mast h) (T.site h)) {d : ℝ}
    (near : ∀ h k ω, far R P (T.tour mast h k ω) (path 1 o r) ≤ d)
    (hd : (2*d + √(2*Fintype.card N) * √(lack R P r r))^2 ≤ Fintype.card N/2) :
    0 < pr P (Frob (Λ × N)) (trial mast R) (trial mast R) ∧
      3/4 * pr P (Frob (Λ × N)) (trial mast R) (trial mast R) ≤
        pr P (Frob (Λ × N)) (trial mast R) (T.pull R (trial mast R)) := by
  have := l.axial_prob
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have m0 : 0 < (Fintype.card Λ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have w0 : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have self : pr P (Frob (Λ × N)) (trial mast R) (trial mast R) =
      (Fintype.card Λ : ℝ)^2 * Fintype.card N := by
    rw [pr_apply]
    simp only [trial_mirror flat,real_inner_self_eq_norm_sq,trial_norm]
    rw [integral_const,probReal_univ,one_smul]
  have s0 : 0 ≤ share Λ Ω * share Λ Ω := mul_self_nonneg _
  have base (h h' k k' : Λ) (ω ω' : Ω) := (trace_least (R := R) (P := P.map axial)
    (T.tour_cont (mast := mast) h k ω) ((T.tour_cont (mast := mast) h' k' ω').comp
      (shift_cont (unit 0))) (T.tour_far l hβ hr route near h h' k k' ω ω') hd).mul s0
  have all := (Least.sum fun h => Least.sum fun h' => Least.sum fun k => Least.sum fun k' =>
    Least.sum fun ω => Least.sum fun ω' => base h h' k k' ω ω').2
  rw [self]
  refine ⟨by positivity,?_⟩
  rw [pr_apply]
  simp only [trial_mirror flat,T.trial_inner]
  refine le_of_eq_of_le ?_ all
  rw [share]
  field_simp

end

end
end Theory.WilsonLoom
