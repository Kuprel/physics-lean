import CheckWilson
import math.WilsonStrongCoupling

/-!
# The lattice mass and the area law for the public Wilson law

`wilsonLaw` is the law on periodic lattices from which the public statement of U18 builds
its continuum limits. The results of `math.WilsonMassBound`, `math.WilsonVacuumAxes`,
`math.WilsonPositive`, `math.WilsonSector`, `math.WilsonHamiltonian` and
`math.WilsonStrongCoupling` are stated here for that law, for the public gauge groups and with
time along the public time axis.

* `exists_infinite`, `exists_transfer`: at every real β the laws on lattices of even side
  have an infinite-volume limit, and every limit has a transfer operator.
* `same_mass`: the lattice mass of a limit is the same in all four directions.
* `gauge_mass`: it is the mass of the gauge invariant states.
* `positive_step`, `one_step`: at every β ≥ 0 one step in time is a positive operator, and the
  lattice mass is decided by one time step of gauge invariant local observables.
* `step_kernel`, `has_hamiltonian`, `lowest_energy`: at every β > 0 that operator is injective on
  the closed span of the gauge invariant states. It is e^(-A) there for exactly one operator A,
  which is self-adjoint and nonnegative. The lattice mass is the lowest energy above the vacuum.
* `finite_mass`: for every gauge group with more than one element, in particular every simple
  one (`simple_nontrivial`), and every β > 0 the lattice mass is finite, with an explicit
  bound.
* `mass_between`: for 0 < β ≤ 1/1152 it is also at least log 2 and at least
  log(1/β) - log 576.
* `unique_infinite`, `full_limit`: in that range there is only one limit.
* `area_law`: in that range, if the group has a central element z with 1 - z invertible,
  rectangular loops obey an area law. `special_area_law` is the case of SU(n), n ≥ 2.

The lattice spacing is fixed throughout. For every Wilson family with the public
regularity condition the coefficient eventually exceeds 1/1152 as the spacing goes to zero
(`WilsonPublicCheck.scaling`). So nothing here bounds the mass of a continuum theory from
below, and U18 is not proved.
-/

set_option autoImplicit false

namespace WilsonPublicCheck.LatticeMass
open Theory YangMills MeasureTheory Set Filter Topology Matrix
open scoped InnerProductSpace ComplexConjugate Matrix.Norms.Frobenius
noncomputable section
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

/-- Links of the infinite lattice ℤ⁴. -/
abbrev Edge := (Axis → ℤ) × Axis

variable {g : GaugeGroup}

/-- A public periodic configuration read on the infinite lattice. -/
def periodic {l : ℕ+} (U : Configuration g l) : Edge → g.image :=
  fun e => U (fun a => ((e.1 a : ℤ) : ZMod l.val),e.2)

/-- The even period 2n+2. -/
def even (n : ℕ) : ℕ+ := ⟨2*n+2,by omega⟩

/-- P is an infinite-volume limit of the public Wilson laws with coefficient β. -/
structure InfiniteVolume (g : GaugeGroup) (haar : Measure g.image) (β : ℝ)
    (P : Measure (Edge → g.image)) : Prop where
  prob : IsProbabilityMeasure P
  tends : ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧ ∀ f : C(Edge → g.image,ℝ),
    Tendsto (fun n => ∫ U, f (periodic U) ∂wilsonLaw g (even n) β haar) l (𝓝 (∫ x, f x ∂P))

theorem torus_public (ν : Measure g.image) (β : ℝ) (n : ℕ) (f : C(Edge → g.image,ℝ)) :
    ∫ x, f x ∂WilsonInfinite.torus (colour g) ν β (2*n+1) =
      ∫ U, f (periodic U) ∂wilsonLaw g (even n) β ν := by
  rw [WilsonInfinite.torus_integral,← same_law]
  rfl

theorem infinite_iff {ν : Measure g.image} {β : ℝ} {P : Measure (Edge → g.image)} :
    InfiniteVolume g ν β P ↔ WilsonVacuum.Limit (colour g) ν β P := by
  constructor
  · rintro ⟨p,l,a,b,t⟩
    exact ⟨p,l,a,b,fun f => (tendsto_congr fun n => torus_public ν β n f).mpr (t f)⟩
  rintro ⟨p,l,a,b,t⟩
  exact ⟨p,l,a,b,fun f => (tendsto_congr fun n => torus_public ν β n f).mp (t f)⟩

/-! ## Simple gauge groups are not trivial -/

theorem exp_slope {m : Type} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
  simpa using! hasDerivAt_exp_smul_const X (0:ℝ)

/-- A simple gauge group has more than one element. -/
theorem simple_nontrivial (hg : g.IsSimple) : Nontrivial g.image := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  obtain ⟨⟨X,hX,Y,_,ne⟩,_⟩ := hg
  have e (t : ℝ) : NormedSpace.exp (t • X) = 1 := by
    obtain ⟨u,hu⟩ := (g.generates X).mp hX t
    exact hu.symm.trans (congrArg (fun v : g.image => v.val.val) (Subsingleton.elim u 1))
  have d := exp_slope X
  rw [show (fun t : ℝ => NormedSpace.exp (t • X)) = fun _ => 1 from funext e] at d
  have z : X = 0 := d.unique (hasDerivAt_const (0:ℝ) 1)
  exact ne (by rw [z,zero_mul,mul_zero,sub_self])

theorem moves [Nontrivial g.image] : ∃ u, (colour g).ρ u ≠ 1 := by
  obtain ⟨u,hu⟩ := exists_ne (1 : g.image)
  exact ⟨u,fun e => hu (Subtype.ext (Subtype.ext e))⟩

/-! ## The transfer operator and the lattice mass -/

section
open WilsonVacuum (HalfAlong RealizesAlong oneAlong GaugeInvariant connectedAlong physical)
open PositiveHeat (GeneratesOn)
variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
  {P : Measure (Edge → g.image)}

omit [ν.IsHaarMeasure] in
/-- The public laws have infinite-volume limits at every real β. -/
theorem exists_infinite (β : ℝ) : ∃ P, InfiniteVolume g ν β P := by
  obtain ⟨P,h⟩ := WilsonVacuum.exists_limit (colour g) ν β
  exact ⟨P,infinite_iff.mpr h⟩

variable {ν}

/-- Every limit has a transfer operator for one step along the public time axis. -/
theorem exists_transfer (h : InfiniteVolume g ν β P) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (vec : HalfAlong g.image timeAxis →ₗ[ℂ] H) (T : H →L[ℂ] H),
      RealizesAlong timeAxis P vec T :=
  (infinite_iff.mp h).along timeAxis

/-- The choice of the time axis does not matter: at every real β the lattice mass is the same
in all four directions. -/
theorem same_mass (h : InfiniteVolume g ν β P) {a b : Axis} {H K : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {vec : HalfAlong g.image a →ₗ[ℂ] H} {T : H →L[ℂ] H}
    {vec' : HalfAlong g.image b →ₗ[ℂ] K} {S : K →L[ℂ] K} (r : RealizesAlong a P vec T)
    (s : RealizesAlong b P vec' S) {q : ℝ} (hq : 0 ≤ q) :
    (∀ ψ, ⟪vec (oneAlong a),ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ q * ‖ψ‖) ↔
      ∀ ψ, ⟪vec' (oneAlong b),ψ⟫_ℂ = 0 → ‖S ψ‖ ≤ q * ‖ψ‖ :=
  r.same_mass s (infinite_iff.mp h) hq

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {vec : HalfAlong g.image timeAxis →ₗ[ℂ] H} {T : H →L[ℂ] H}

/-- **The lattice mass is the mass of the gauge invariant states**, at every real β. -/
theorem gauge_mass (h : InfiniteVolume g ν β P) (r : RealizesAlong timeAxis P vec T) {q : ℝ}
    (hq : 0 ≤ q) : (∀ ψ, ⟪vec (oneAlong timeAxis),ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ q * ‖ψ‖) ↔
      ∀ F, GaugeInvariant F.1 → ⟪vec (oneAlong timeAxis),vec F⟫_ℂ = 0 →
        ‖T (vec F)‖ ≤ q * ‖vec F‖ :=
  r.gauge_mass (infinite_iff.mp h) hq

/-- **One step in time is a positive operator** for every public gauge group at every β ≥ 0,
in every infinite-volume limit. -/
theorem positive_step (hb : 0 ≤ β) (h : InfiniteVolume g ν β P)
    (r : RealizesAlong timeAxis P vec T) : T.IsPositive :=
  r.positive (infinite_iff.mp h) hb

/-- **The lattice mass is decided by one time step of gauge invariant local observables.** For
β ≥ 0 it is at least m if and only if the connected correlation of each of them with its copy
one step later is at most e^(-m) times the one at separation zero. -/
theorem one_step (hb : 0 ≤ β) (h : InfiniteVolume g ν β P)
    (r : RealizesAlong timeAxis P vec T) (m : ℝ) :
    (∀ ψ, ⟪vec (oneAlong timeAxis),ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ Real.exp (-m) * ‖ψ‖) ↔
      ∀ F, GaugeInvariant F.1 → (connectedAlong timeAxis P F 1).re ≤
        Real.exp (-m) * (connectedAlong timeAxis P F 0).re :=
  r.gauge_step (infinite_iff.mp h) hb (Real.exp_pos _).le

/-- The public gauge groups consist of matrices, so the representation in the Wilson action is
faithful. -/
theorem faithful : Function.Injective (colour g).ρ := fun _ _ e => Subtype.ext (Subtype.ext e)

/-- **The kernel of one step in time**, for every public gauge group and every β > 0. A state is
killed if and only if it is orthogonal to the states of all gauge invariant local observables. -/
theorem step_kernel (hβ : 0 < β) (h : InfiniteVolume g ν β P)
    (r : RealizesAlong timeAxis P vec T) (ψ : H) :
    T ψ = 0 ↔ ∀ F, GaugeInvariant F.1 → ⟪vec F,ψ⟫_ℂ = 0 :=
  r.kernel (infinite_iff.mp h) hβ faithful ψ

/-- **The public lattice theory has a Hamiltonian at every β > 0**, for every public gauge group
and in every infinite-volume limit. On the physical states, the closed span of the gauge
invariant ones, one step in time is e^(-A) for exactly one operator A. -/
theorem has_hamiltonian (hβ : 0 < β) (h : InfiniteVolume g ν β P)
    (r : RealizesAlong timeAxis P vec T) :
    ∃! A : physical vec →ₗ.[ℂ] physical vec, GeneratesOn A T :=
  r.hamiltonian (infinite_iff.mp h) hβ faithful

/-- **The lattice mass is the lowest energy above the vacuum.** The Hamiltonian is self-adjoint
and nonnegative. For every real m, the mass is at least m if and only if every energy above the
vacuum is at least m. -/
theorem lowest_energy (h : InfiniteVolume g ν β P) (r : RealizesAlong timeAxis P vec T)
    {A : physical vec →ₗ.[ℂ] physical vec} (k : GeneratesOn A T) :
    IsSelfAdjoint A ∧ (∀ x y : physical vec, (x,y) ∈ A.graph → 0 ≤ (⟪x,y⟫_ℂ).re) ∧
      ∀ m : ℝ, (∀ ψ, ⟪vec (oneAlong timeAxis),ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ Real.exp (-m) * ‖ψ‖) ↔
        ∀ x y : physical vec, (x,y) ∈ A.graph → ⟪vec (oneAlong timeAxis),(x : H)⟫_ℂ = 0 →
          m * ‖x‖^2 ≤ (⟪x,y⟫_ℂ).re :=
  have e := r.energy (infinite_iff.mp h) k
  ⟨e.1,e.2.1,e.2.2.2.1⟩

/-- **For every gauge group with more than one element, and every β > 0, the lattice mass is
finite.** There is a gauge invariant local observable of mean zero whose state survives one
step in time, and the mass has an explicit bound. By `simple_nontrivial` this covers every
simple gauge group. -/
theorem finite_mass [Nontrivial g.image] (hβ : 0 < β) (h : InfiniteVolume g ν β P)
    (r : RealizesAlong timeAxis P vec T) :
    (∃ F, GaugeInvariant F.1 ∧ ⟪vec (oneAlong timeAxis),vec F⟫_ℂ = 0 ∧ T (vec F) ≠ 0) ∧
    ∀ m : ℝ, (∀ F, GaugeInvariant F.1 → ⟪vec (oneAlong timeAxis),vec F⟫_ℂ = 0 →
        ‖T (vec F)‖ ≤ Real.exp (-m) * ‖vec F‖) →
      m ≤ 140 * β + 4 * Real.log (1/β) + Real.log (49152 * ((g.n+1 : ℕ) : ℝ)^10) :=
  ⟨r.finite_gap (infinite_iff.mp h) hβ moves,fun m b => by
    simpa only [Fintype.card_fin] using r.mass_le (infinite_iff.mp h) hβ moves b⟩

/-- **Mass gap of the public lattice theory at strong coupling.** For all states the lattice
mass is at least log 2 and at least log(1/β) - log 576. For gauge invariant local observables
it is at most the bound of `finite_mass`. -/
theorem mass_between [Nontrivial g.image] (hβ : 0 < β) (hs : β ≤ 1/1152)
    (h : InfiniteVolume g ν β P) (r : RealizesAlong timeAxis P vec T) :
    (∀ ψ, ⟪vec (oneAlong timeAxis),ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ 1/2 * ‖ψ‖) ∧
    (∀ ψ, ⟪vec (oneAlong timeAxis),ψ⟫_ℂ = 0 →
      ‖T ψ‖ ≤ Real.exp (-(Real.log (1/β) - Real.log 576)) * ‖ψ‖) ∧
    ∀ m : ℝ, (∀ F, GaugeInvariant F.1 → ⟪vec (oneAlong timeAxis),vec F⟫_ℂ = 0 →
        ‖T (vec F)‖ ≤ Real.exp (-m) * ‖vec F‖) →
      m ≤ 140 * β + 4 * Real.log (1/β) + Real.log (49152 * ((g.n+1 : ℕ) : ℝ)^10) :=
  ⟨r.strong (infinite_iff.mp h) hβ.le hs,
    (r.mass_between (infinite_iff.mp h) hβ hs moves).1,(finite_mass hβ h r).2⟩

/-- At strong coupling there is only one infinite-volume limit. -/
theorem unique_infinite (hb : 0 ≤ β) (hs : β ≤ 1/1152) {Q : Measure (Edge → g.image)}
    (h : InfiniteVolume g ν β P) (k : InfiniteVolume g ν β Q) : P = Q :=
  ((infinite_iff.mp h).unique hb hs).trans ((infinite_iff.mp k).unique hb hs).symm

/-- At strong coupling the limit exists along all periods, odd or even. -/
theorem full_limit (hb : 0 ≤ β) (hs : β ≤ 1/1152) (h : InfiniteVolume g ν β P)
    (f : C(Edge → g.image,ℝ)) :
    Tendsto (fun n : ℕ => ∫ U, f (periodic U) ∂wilsonLaw g n.succPNat β ν) atTop
      (𝓝 (∫ x, f x ∂P)) := by
  rw [(infinite_iff.mp h).unique hb hs]
  refine (WilsonInfinite.state_tendsto (colour g) ν hb hs f).congr fun n => ?_
  rw [← same_law g n.succPNat β ν]
  rfl

end

/-! ## The area law -/

section
variable {ν : Measure g.image} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}

/-- **Area law for the public Wilson law.** The loop starts at y and has T links in
direction a and r links in direction j. The bound does not depend on the period l. -/
theorem area_law (l : ℕ+) (hb : 0 ≤ β) (hs : β ≤ 1/1152) {z : g.image}
    (hz : ∀ u, z*u = u*z) (hu : IsUnit (1 - z.val.val)) {a j : Axis} (h : j ≠ a) (y : Site l)
    (r T : ℕ) (hr : 2*r ≤ l.val) (hT : T ≤ l.val) :
    |∫ U, (WilsonAreaLaw.loop a j y r T U).val.val.trace.re / ((g.n+1 : ℕ) : ℝ)
      ∂wilsonLaw g l β ν| ≤
      8 * ((g.n+1 : ℕ) : ℝ)^3 * (32 * ((g.n+1 : ℕ) : ℝ)^2 * (1/2 : ℝ)^r)^T := by
  rw [← same_law]
  have k := WilsonAreaLaw.area_law (colour g) ν (L := l.val) hb hs hz hu h y r T hr hT
  simp only [WilsonTransfer.Colour.trace,Fintype.card_fin] at k
  exact k

end

/-! ## SU(n) as a public gauge group -/

section
variable {m : Type} [Fintype m] [DecidableEq m]

theorem det_smooth : Differentiable ℝ (fun M : Matrix m m ℂ => M.det) := by
  have entry (i j : m) : Differentiable ℝ (fun M : Matrix m m ℂ => M i j) :=
    ((entryLinearMap ℝ ℂ i j : Matrix m m ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap).differentiable
  simp only [det_apply]
  refine Differentiable.fun_sum fun σ _ => Differentiable.fun_const_smul ?_ _
  exact fun M => (HasFDerivAt.finsetProd fun i _ => (entry (σ i) i M).hasFDerivAt).differentiableAt

/-- The determinant of a one-parameter group starts with slope tr X. -/
theorem det_slope (X : Matrix m m ℂ) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • X)).det) X.trace 0 := by
  let L := fderiv ℝ (fun M : Matrix m m ℂ => M.det) 1
  have line : HasDerivAt (fun t : ℝ => (1 + t • X).det) (L X) 0 := by
    have c : HasDerivAt (fun t : ℝ => 1 + t • X) X 0 := by
      have a := ((hasDerivAt_id (0:ℝ)).smul_const X).const_add (1 : Matrix m m ℂ)
      rw [one_smul] at a
      exact a
    have d : HasFDerivAt (fun M : Matrix m m ℂ => M.det) L (1 + (0:ℝ) • X) := by
      rw [zero_smul,add_zero]
      exact (det_smooth 1).hasFDerivAt
    exact d.comp_hasDerivAt (0:ℝ) c
  have exact : HasDerivAt (fun t : ℝ => (1 + t • X).det) X.trace 0 := by
    let q := (det (1 + (Polynomial.X : Polynomial ℂ) • X.map Polynomial.C)).divX.divX
    have p : HasDerivAt (fun r : ℂ => 1 + X.trace * r + q.eval r * r^2) X.trace ((0:ℝ):ℂ) := by
      have a := ((hasDerivAt_id (0:ℂ)).const_mul X.trace).const_add 1
      have b := (q.hasDerivAt 0).mul (hasDerivAt_pow 2 (0:ℂ))
      exact (a.add b).congr_deriv (by simp)
    refine p.comp_ofReal.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    change (1 + t • X).det = _
    rw [← Complex.coe_smul,det_one_add_smul]
  have e : L X = X.trace := line.unique exact
  have d : HasFDerivAt (fun M : Matrix m m ℂ => M.det) L (NormedSpace.exp ((0:ℝ) • X)) := by
    rw [zero_smul,NormedSpace.exp_zero]
    exact (det_smooth 1).hasFDerivAt
  exact e ▸ d.comp_hasDerivAt (0:ℝ) (exp_slope X)

/-- The one-parameter group of a traceless matrix has determinant one. -/
theorem det_curve {X : Matrix m m ℂ} (h : X.trace = 0) (t : ℝ) :
    (NormedSpace.exp (t • X)).det = 1 := by
  let φ (t : ℝ) := (NormedSpace.exp (t • X)).det
  have add (s t : ℝ) : φ (s+t) = φ s * φ t := by
    simp only [φ]
    rw [← det_mul,← exp_add_of_commute _ _ ((Commute.refl X).smul_left s |>.smul_right t),add_smul]
  have d (t : ℝ) : HasDerivAt φ 0 t := by
    have a : HasDerivAt φ 0 (t - t) := by
      rw [sub_self,← h]
      exact det_slope X
    have b := (a.comp_sub_const t t).const_mul (φ t)
    rw [mul_zero] at b
    refine b.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    change φ s = φ t * φ (s-t)
    rw [← add,add_sub_cancel]
  have c := is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt) (fun u => (d u).deriv) t 0
  change φ t = 1
  rw [c]
  simp [φ]

end

/-- SU(n+1) in its defining representation, as a public gauge group. -/
def special (n : ℕ) : GaugeGroup where
  n := n
  image :=
    { carrier := {u | u.val.det = 1}
      mul_mem' := fun {a b} ha hb => by
        change (a.val * b.val).det = 1
        rw [det_mul,show a.val.det = 1 from ha,show b.val.det = 1 from hb,one_mul]
      one_mem' := det_one
      inv_mem' := fun {a} ha => by
        change (a.valᴴ).det = 1
        rw [det_conjTranspose,show a.val.det = 1 from ha,star_one] }
  imageClosed := isClosed_eq continuous_subtype_val.matrix_det continuous_const
  lieAlgebra :=
    { carrier := {X | Xᴴ = -X ∧ X.trace = 0}
      add_mem' := fun {a b} ha hb => ⟨by rw [conjTranspose_add,ha.1,hb.1,neg_add],
        by rw [trace_add,ha.2,hb.2,add_zero]⟩
      zero_mem' := ⟨by simp,by simp⟩
      smul_mem' := fun c {a} ha => ⟨by
        rw [conjTranspose_smul,star_trivial,ha.1,smul_neg],by rw [trace_smul,ha.2,smul_zero]⟩ }
  generates X := by
    have cancel (t : ℝ) : NormedSpace.exp (t • X) * NormedSpace.exp (t • (-X)) = 1 := by
      rw [← exp_add_of_commute _ _ ((Commute.refl X).neg_right.smul_left t |>.smul_right t),
        ← smul_add,add_neg_cancel,smul_zero,NormedSpace.exp_zero]
    have star (t : ℝ) : (NormedSpace.exp (t • X))ᴴ = NormedSpace.exp (t • Xᴴ) := by
      rw [← exp_conjTranspose,conjTranspose_smul,star_trivial]
    constructor
    · rintro ⟨s,z⟩ t
      have u : NormedSpace.exp (t • X) ∈ unitaryGroup (Fin (n+1)) ℂ := by
        rw [mem_unitaryGroup_iff,star_eq_conjTranspose,star,s]
        exact cancel t
      exact ⟨⟨⟨_,u⟩,det_curve z t⟩,rfl⟩
    intro h
    constructor
    · have e (t : ℝ) : NormedSpace.exp (t • Xᴴ) = NormedSpace.exp (t • (-X)) := by
        obtain ⟨u,hu⟩ := h t
        have o : (NormedSpace.exp (t • X))ᴴ * NormedSpace.exp (t • X) = 1 := by
          rw [← hu]
          exact mem_unitaryGroup_iff'.mp u.1.property
        rw [star] at o
        exact left_inv_eq_right_inv o (cancel t)
      have a := exp_slope Xᴴ
      rw [funext e] at a
      exact a.unique (exp_slope (-X))
    have e (t : ℝ) : (NormedSpace.exp (t • X)).det = 1 := by
      obtain ⟨u,hu⟩ := h t
      rw [← hu]
      exact u.2
    have a := det_slope X
    rw [funext e] at a
    exact a.unique (hasDerivAt_const (0:ℝ) 1)

/-- The central element exp(2πi/(n+1)) of the public SU(n+1). -/
def rotor (n : ℕ) : (special n).image :=
  ⟨⟨(WilsonStrongCoupling.centre (n+1)).val,
    (mem_specialUnitaryGroup_iff.mp (WilsonStrongCoupling.centre (n+1)).property).1⟩,
    (mem_specialUnitaryGroup_iff.mp (WilsonStrongCoupling.centre (n+1)).property).2⟩

theorem rotor_unit {n : ℕ} (hn : 1 ≤ n) : IsUnit (1 - (rotor n).val.val) :=
  WilsonStrongCoupling.centre_unit (n := n+1) (by omega)

/-- For n ≥ 1 the public SU(n+1) has more than one element, so `finite_mass` and
`mass_between` apply to it. -/
theorem special_nontrivial {n : ℕ} (hn : 1 ≤ n) : Nontrivial (special n).image :=
  ⟨rotor n,1,fun e => by
    have u := rotor_unit hn
    have z : 1 - (rotor n).val.val = 0 := by
      rw [e]
      exact sub_self _
    rw [z] at u
    exact not_isUnit_zero u⟩

/-- **Confinement for the public SU(n+1) with n ≥ 1, at strong coupling.** -/
theorem special_area_law {n : ℕ} (hn : 1 ≤ n) {ν : Measure (special n).image}
    [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} (l : ℕ+) (hb : 0 ≤ β) (hs : β ≤ 1/1152)
    {a j : Axis} (h : j ≠ a) (y : Site l) (r T : ℕ) (hr : 2*r ≤ l.val) (hT : T ≤ l.val) :
    |∫ U, (WilsonAreaLaw.loop a j y r T U).val.val.trace.re / ((n+1 : ℕ) : ℝ)
      ∂wilsonLaw (special n) l β ν| ≤
      8 * ((n+1 : ℕ) : ℝ)^3 * (32 * ((n+1 : ℕ) : ℝ)^2 * (1/2 : ℝ)^r)^T := by
  refine area_law (g := special n) l hb hs (z := rotor n) (fun u => ?_) ?_ h y r T hr hT
  · refine Subtype.ext (Subtype.ext ?_)
    change (Complex.exp _ • (1 : Matrix (Fin ((special n).n+1)) (Fin ((special n).n+1)) ℂ)) *
      u.val.val = u.val.val * (Complex.exp _ • 1)
    rw [Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
  exact rotor_unit hn

/-! ## The definitions behind the statements, written out -/

example {l : ℕ+} (U : Configuration g l) (v : Axis → ℤ) (i : Axis) :
    periodic U (v,i) = U (fun a => ((v a : ℤ) : ZMod l.val),i) := rfl
example (h : (Axis → ℤ) → g.image) (x : Edge → g.image) (v : Axis → ℤ) (i : Axis) :
    WilsonVacuum.regauge h x (v,i) = h v * x (v,i) * (h (v + Pi.single i 1))⁻¹ := rfl
example (F : WilsonVacuum.HalfAlong g.image timeAxis) : WilsonVacuum.GaugeInvariant F.1 ↔
    ∀ (h : (Axis → ℤ) → g.image) (x : Edge → g.image),
      F.1 (WilsonVacuum.regauge h x) = F.1 x := Iff.rfl
example (x : Edge → g.image) (v : Axis → ℤ) (i : Axis) :
    WilsonVacuum.reflectAlong timeAxis x (v,i) =
      if i = timeAxis then (x (Function.update v timeAxis (-(v timeAxis) - 1),i))⁻¹
      else x (Function.update v timeAxis (-(v timeAxis)),i) := rfl
example (F : C(Edge → g.image,ℂ)) : F ∈ WilsonVacuum.HalfAlong g.image timeAxis ↔
    ∃ s : Finset Edge, (∀ e ∈ s, 0 ≤ e.1 timeAxis) ∧
      ∀ x y, (∀ e ∈ s, x e = y e) → F x = F y := Iff.rfl
example (F : WilsonVacuum.HalfAlong g.image timeAxis) (x : Edge → g.image) :
    (WilsonVacuum.laterAlong timeAxis F).1 x =
      F.1 (fun e => x (e.1 + Pi.single timeAxis 1,e.2)) := rfl
example (P : Measure (Edge → g.image)) (F : WilsonVacuum.HalfAlong g.image timeAxis) (n : ℕ) :
    WilsonVacuum.connectedAlong timeAxis P F n =
      ∫ x, conj (F.1 (WilsonVacuum.reflectAlong timeAxis x)) *
        F.1 (fun e => x (e.1 + Pi.single timeAxis (n:ℤ),e.2)) ∂P -
      (∫ x, conj (F.1 (WilsonVacuum.reflectAlong timeAxis x)) ∂P) * ∫ x, F.1 x ∂P := rfl
example {l : ℕ+} (a : Axis) (y : Site l) (n : ℕ) (U : Configuration g l) :
    WilsonAreaLaw.path a y (n+1) U = WilsonAreaLaw.path a y n U * U (y + n • Pi.single a 1,a) :=
  rfl
example {l : ℕ+} (a j : Axis) (y : Site l) (r T : ℕ) (U : Configuration g l) :
    WilsonAreaLaw.loop a j y r T U = WilsonAreaLaw.path a y T U *
      WilsonAreaLaw.path j (y + T • Pi.single a 1) r U *
      (WilsonAreaLaw.path a (y + r • Pi.single j 1) T U)⁻¹ * (WilsonAreaLaw.path j y r U)⁻¹ := rfl

end
end WilsonPublicCheck.LatticeMass

#print axioms WilsonPublicCheck.LatticeMass.infinite_iff
#print axioms WilsonPublicCheck.LatticeMass.simple_nontrivial
#print axioms WilsonPublicCheck.LatticeMass.exists_infinite
#print axioms WilsonPublicCheck.LatticeMass.exists_transfer
#print axioms WilsonPublicCheck.LatticeMass.same_mass
#print axioms WilsonPublicCheck.LatticeMass.gauge_mass
#print axioms WilsonPublicCheck.LatticeMass.positive_step
#print axioms WilsonPublicCheck.LatticeMass.one_step
#print axioms WilsonPublicCheck.LatticeMass.step_kernel
#print axioms WilsonPublicCheck.LatticeMass.has_hamiltonian
#print axioms WilsonPublicCheck.LatticeMass.lowest_energy
#print axioms WilsonPublicCheck.LatticeMass.finite_mass
#print axioms WilsonPublicCheck.LatticeMass.mass_between
#print axioms WilsonPublicCheck.LatticeMass.unique_infinite
#print axioms WilsonPublicCheck.LatticeMass.full_limit
#print axioms WilsonPublicCheck.LatticeMass.area_law
#print axioms WilsonPublicCheck.LatticeMass.special
#print axioms WilsonPublicCheck.LatticeMass.special_nontrivial
#print axioms WilsonPublicCheck.LatticeMass.special_area_law
