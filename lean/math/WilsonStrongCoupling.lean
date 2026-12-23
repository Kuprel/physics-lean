import math.WilsonAreaLaw
import math.WilsonHamiltonian
import math.SpecialHaar

/-!
# SU(n) lattice Yang–Mills theory: confinement and the mass gap at strong coupling

The area law passes from tori to the infinite-volume state on ℤ⁴, where it holds
for rectangles of every size. For SU(n) with n ≥ 2 in its defining representation
the centre contains exp(2πi/n), so both the area law and the gap of the transfer
operator hold for 0 ≤ β ≤ 1/1152 with no further assumption.

At every β > 0 the lattice mass is finite, with an explicit upper bound
(`special_mass_finite`). At strong coupling it lies between two multiples of log(1/β)
(`special_mass_between`). No positive lower bound is proved for β > 1/1152.

At every β ≥ 0 one step in time is a positive operator T (`special_positive`), and the lattice
mass is decided by one time step of gauge invariant local observables (`special_one_step`).

At every β > 0 the operator T is injective on the physical states, the closed span of the gauge
invariant ones. There is exactly one Hamiltonian A with T = e^(-A) on them
(`special_hamiltonian`), and the lattice mass is its lowest energy above the vacuum.

These are statements about the lattice theory at fixed spacing. They are not the
continuum theory, which needs β → ∞.
-/

set_option autoImplicit false

namespace Theory.WilsonStrongCoupling
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open scoped InnerProductSpace ComplexConjugate
noncomputable section

/-! ## Loops on ℤ^d -/

section
variable [Extra]
variable {G : Type} [Group G]

/-- The product of n successive links in direction a, starting at y. -/
def path (a : Axis) (y : Axis → ℤ) : ℕ → (Cell → G) → G
  | 0, _ => 1
  | n+1, x => path a y n x * x (y + n • unit a,a)

/-- The holonomy around a rectangle with T links in direction a and r links in direction j. -/
def loop (a j : Axis) (y : Axis → ℤ) (r T : ℕ) (x : Cell → G) : G :=
  path a y T x * path j (y + T • unit a) r x * (path a (y + r • unit j) T x)⁻¹ * (path j y r x)⁻¹

theorem wrap_steps (L : ℕ) (y : Axis → ℤ) (a : Axis) (n : ℕ) :
    wrapSite L (y + n • unit a) = wrapSite L y + n • side L a := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,succ_nsmul,← add_assoc,wrap_add,ih,add_assoc]

theorem path_unroll (L : ℕ) (a : Axis) (y : Axis → ℤ) (n : ℕ) (x : Link L → G) :
    path a y n (unroll L x) = WilsonAreaLaw.path a (wrapSite L y) n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [path,WilsonAreaLaw.path,ih,← wrap_steps]
    rfl

theorem loop_unroll (L : ℕ) (a j : Axis) (y : Axis → ℤ) (r T : ℕ) (x : Link L → G) :
    loop a j y r T (unroll L x) = WilsonAreaLaw.loop a j (wrapSite L y) r T x := by
  simp only [loop,WilsonAreaLaw.loop,path_unroll,wrap_steps]

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem path_cont (a : Axis) (y : Axis → ℤ) (n : ℕ) : Continuous (path (G := G) a y n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ih.mul (continuous_apply _)

theorem loop_cont (a j : Axis) (y : Axis → ℤ) (r T : ℕ) :
    Continuous (loop (G := G) a j y r T) :=
  (((path_cont _ _ _).mul (path_cont _ _ _)).mul (path_cont _ _ _).inv).mul (path_cont _ _ _).inv

end

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] (R : Colour G N) (ν : Measure G)
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}

/-- **Area law in infinite volume.** It holds for every rectangle in every coordinate plane. -/
theorem area_law (hb : 0 ≤ β) (hs : β ≤ 1/1152) {z : G} (hz : ∀ g, z*g = g*z)
    (hu : IsUnit (1 - R.ρ z)) {a j : Axis} (h : j ≠ a) (y : Axis → ℤ) (r T : ℕ) :
    |∫ x, R.trace (loop a j y r T x) ∂state R ν β| ≤
      8 * (Fintype.card N : ℝ)^3 * (32 * (Fintype.card N : ℝ)^2 * (1/2 : ℝ)^r)^T := by
  have t := state_tendsto R ν hb hs ⟨fun x => R.trace (loop a j y r T x),
    R.cont_trace.comp (loop_cont a j y r T)⟩
  refine le_of_tendsto t.abs ?_
  filter_upwards [eventually_ge_atTop (2*r + T)] with n hn
  simp only [ContinuousMap.coe_mk,loop_unroll]
  exact WilsonAreaLaw.area_law R ν hb hs hz hu h _ r T (by omega) (by omega)

end

/-! ## SU(n) -/

section
open Theory.SpecialColour Matrix

/-- The defining representation of SU(n). -/
def defining (n : ℕ) : Colour (SU n) (Fin n) where
  ρ := standard n
  cont := continuous_subtype_val
  unitary _ := rfl

/-- The central element exp(2πi/n). -/
def centre (n : ℕ) [NeZero n] : SU n :=
  ⟨Complex.exp (2*Real.pi*Complex.I/n) • 1,by
    have u := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
    have s : ‖Complex.exp (2*Real.pi*Complex.I/n)‖ = 1 := u.norm'_eq_one (NeZero.ne n)
    refine mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr ?_,?_⟩
    · rw [star_smul,star_one,smul_mul_smul_comm,one_mul,Complex.star_def,Complex.mul_conj,
        Complex.normSq_eq_norm_sq,s]
      simp
    rw [det_smul,det_one,mul_one,Fintype.card_fin,u.pow_eq_one]⟩

variable {n : ℕ} [NeZero n]

theorem centre_comm (g : SU n) : centre n * g = g * centre n :=
  Subtype.ext (by simp [centre])

theorem centre_unit (h : 2 ≤ n) : IsUnit (1 - (defining n).ρ (centre n)) := by
  have u := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  have k : (1 - Complex.exp (2*Real.pi*Complex.I/n)) ≠ 0 := sub_ne_zero.mpr (u.ne_one h).symm
  have e : 1 - (defining n).ρ (centre n) = (1 - Complex.exp (2*Real.pi*Complex.I/n)) • 1 := by
    rw [sub_smul,one_smul]
    rfl
  rw [e,← Algebra.algebraMap_eq_smul_one]
  exact (IsUnit.mk0 _ k).map _

variable {β : ℝ} (hb : 0 ≤ β) (hs : β ≤ 1/1152)
include hb hs

/-- **Confinement for SU(n), n ≥ 2, at strong coupling on ℤ⁴.** -/
theorem special_area_law (h : 2 ≤ n) {a j : Axis} (hj : j ≠ a) (y : Axis → ℤ) (r T : ℕ) :
    |∫ x, (defining n).trace (loop a j y r T x) ∂state (defining n) (haar n) β| ≤
      8 * (n : ℝ)^3 * (32 * (n : ℝ)^2 * (1/2 : ℝ)^r)^T := by
  simpa only [Fintype.card_fin] using
    area_law (defining n) (haar n) hb hs centre_comm (centre_unit h) hj y r T

/-- **Mass gap for SU(n), n ≥ 2, at strong coupling on ℤ⁴.** -/
theorem special_mass_gap (h : 2 ≤ n) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (vec : WilsonVacuum.Half (SU n) →ₗ[ℂ] H) (T : H →L[ℂ] H),
      DenseRange vec ∧
      (∀ F E, ⟪vec F,vec E⟫_ℂ =
        ∫ x, conj (F.1 (WilsonVacuum.reflect x)) * E.1 x ∂state (defining n) (haar n) β) ∧
      (∀ F, T (vec F) = vec (WilsonVacuum.later F)) ∧
      IsSelfAdjoint T ∧ ‖T‖ ≤ 1 ∧ ‖vec WilsonVacuum.one‖ = 1 ∧
      T (vec WilsonVacuum.one) = vec WilsonVacuum.one ∧
      (∀ ψ, ⟪vec WilsonVacuum.one,ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ 1/2 * ‖ψ‖) ∧
      spectrum ℂ T ⊆ {1} ∪ Metric.closedBall 0 (1/2) ∧
      ∃ ψ, ψ ≠ 0 ∧ ⟪vec WilsonVacuum.one,ψ⟫_ℂ = 0 := by
  have t : Nontrivial (SU n) := ⟨centre n,1,fun e => by
    have u := centre_unit h
    rw [e,map_one,sub_self] at u
    exact not_isUnit_zero u⟩
  obtain ⟨H,_,_,_,vec,T,a,b,c,d,e,f,g,i,k,l⟩ := WilsonVacuum.mass_gap (defining n) (haar n) hb hs
  exact ⟨H,_,_,_,vec,T,a,b,c,d,e,f,g,i,k,l t⟩

end

/-! ## The mass of SU(n) at every positive coupling -/

section
open Theory.SpecialColour Theory.WilsonVacuum Matrix
variable {n : ℕ} [NeZero n]

/-- For n ≥ 2 the defining representation is not trivial. -/
theorem special_moves (h : 2 ≤ n) : ∃ g, (defining n).ρ g ≠ 1 :=
  ⟨centre n,fun e => by
    have u := centre_unit h
    rw [e,sub_self] at u
    exact not_isUnit_zero u⟩

variable {β : ℝ} {P : Measure (Cell → SU n)} {a : Axis} {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {vec : HalfAlong (SU n) a →ₗ[ℂ] H} {T : H →L[ℂ] H}

/-- **The lattice mass of SU(n), n ≥ 2, is finite at every β > 0.** Here P is any
infinite-volume limit of the periodic lattices, and T is one step in time along the axis a.
There is a gauge invariant local observable of mean zero whose state survives the step, and
the mass has an explicit bound. -/
theorem special_mass_finite (h : 2 ≤ n) (hβ : 0 < β) (l : Limit (defining n) (haar n) β P)
    (r : RealizesAlong a P vec T) :
    (∃ F, GaugeInvariant F.1 ∧ ⟪vec (oneAlong a),vec F⟫_ℂ = 0 ∧ T (vec F) ≠ 0) ∧
    ∀ m : ℝ, (∀ F, GaugeInvariant F.1 → ⟪vec (oneAlong a),vec F⟫_ℂ = 0 →
        ‖T (vec F)‖ ≤ Real.exp (-m) * ‖vec F‖) →
      m ≤ 140 * β + 4 * Real.log (1/β) + Real.log (49152 * (n:ℝ)^10) :=
  ⟨r.finite_gap l hβ (special_moves h),fun m g => by
    simpa only [Fintype.card_fin] using r.mass_le l hβ (special_moves h) g⟩

/-- **The lattice mass of SU(n), n ≥ 2, grows like log(1/β) as β → 0.** -/
theorem special_mass_between (h : 2 ≤ n) (hβ : 0 < β) (hs : β ≤ 1/1152)
    (l : Limit (defining n) (haar n) β P) (r : RealizesAlong a P vec T) :
    (∀ ψ, ⟪vec (oneAlong a),ψ⟫_ℂ = 0 →
      ‖T ψ‖ ≤ Real.exp (-(Real.log (1/β) - Real.log 576)) * ‖ψ‖) ∧
    ∀ m : ℝ, (∀ F, GaugeInvariant F.1 → ⟪vec (oneAlong a),vec F⟫_ℂ = 0 →
        ‖T (vec F)‖ ≤ Real.exp (-m) * ‖vec F‖) →
      m ≤ 140 * β + 4 * Real.log (1/β) + Real.log (49152 * (n:ℝ)^10) :=
  ⟨(r.mass_between l hβ hs (special_moves h)).1,(special_mass_finite h hβ l r).2⟩

/-- **One step in time is a positive operator for SU(n)** at every β ≥ 0, in every
infinite-volume limit of the periodic lattices and along every axis. -/
theorem special_positive (hb : 0 ≤ β) (l : Limit (defining n) (haar n) β P)
    (r : RealizesAlong a P vec T) : T.IsPositive := r.positive l hb

/-- **For SU(n) the lattice mass is decided by one time step of gauge invariant local
observables.** For β ≥ 0 it is at least m if and only if the connected correlation of each of
them with its copy one step later is at most e^(-m) times the one at separation zero. -/
theorem special_one_step (hb : 0 ≤ β) (l : Limit (defining n) (haar n) β P)
    (r : RealizesAlong a P vec T) (m : ℝ) :
    (∀ ψ, ⟪vec (oneAlong a),ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ Real.exp (-m) * ‖ψ‖) ↔
      ∀ F, GaugeInvariant F.1 → (connectedAlong a P F 1).re ≤
        Real.exp (-m) * (connectedAlong a P F 0).re :=
  r.gauge_step l hb (Real.exp_pos _).le

omit [NeZero n] in
/-- The defining representation is faithful. -/
theorem defining_faithful : Function.Injective (defining n).ρ := fun _ _ e => Subtype.ext e

/-- **The kernel of one step in time for SU(n)**, at every β > 0. A state is killed if and only
if it is orthogonal to the states of all gauge invariant local observables. So the step is
injective on the closed span of those states. -/
theorem special_kernel (hβ : 0 < β) (l : Limit (defining n) (haar n) β P)
    (r : RealizesAlong a P vec T) (ψ : H) :
    T ψ = 0 ↔ ∀ F, GaugeInvariant F.1 → ⟪vec F,ψ⟫_ℂ = 0 :=
  r.kernel l hβ defining_faithful ψ

/-- **SU(n) lattice Yang–Mills theory has a Hamiltonian at every β > 0.** On the physical
states T = e^(-A) for exactly one operator A, in every infinite-volume limit and along every
axis. By `RealizesAlong.energy` it is self-adjoint and nonnegative, the vacuum has energy
zero, and the lowest energy above the vacuum is the lattice mass. -/
theorem special_hamiltonian (hβ : 0 < β) (l : Limit (defining n) (haar n) β P)
    (r : RealizesAlong a P vec T) :
    ∃! A : physical vec →ₗ.[ℂ] physical vec, PositiveHeat.GeneratesOn A T :=
  r.hamiltonian l hβ defining_faithful

/-- **The lowest energy of SU(n), n ≥ 2, above the vacuum.** At every β > 0 it has an explicit
upper bound. For β ≤ 1/1152 it is at least log(1/β) - log 576, and the Hamiltonian has no
spectrum between zero and that value. -/
theorem special_energy (h : 2 ≤ n) (hβ : 0 < β) (l : Limit (defining n) (haar n) β P)
    (r : RealizesAlong a P vec T) {A : physical vec →ₗ.[ℂ] physical vec}
    (g : PositiveHeat.GeneratesOn A T) :
    (∀ m : ℝ, (∀ x y : physical vec, (x,y) ∈ A.graph → ⟪vec (oneAlong a),(x : H)⟫_ℂ = 0 →
        m * ‖x‖^2 ≤ (⟪x,y⟫_ℂ).re) →
      m ≤ 140 * β + 4 * Real.log (1/β) + Real.log (49152 * (n:ℝ)^10)) ∧
    (β ≤ 1/1152 →
      (∀ x y : physical vec, (x,y) ∈ A.graph → ⟪vec (oneAlong a),(x : H)⟫_ℂ = 0 →
        (Real.log (1/β) - Real.log 576) * ‖x‖^2 ≤ (⟪x,y⟫_ℂ).re) ∧
      ∀ s ∈ Set.Ioo 0 (Real.log (1/β) - Real.log 576), (s:ℂ) ∉ EuclideanGap.spectrum A) :=
  ⟨fun m b => by
    simpa only [Fintype.card_fin] using r.energy_le l hβ (special_moves h) g b,
    fun hs => r.strong_energy l hβ hs g⟩

omit [NeZero n] in
/-- The objects in these theorems exist: at every β there is an infinite-volume limit,
and every limit has a transfer operator in every direction. -/
theorem special_transfer (β : ℝ) (a : Axis) :
    ∃ P : Measure (Cell → SU n), Limit (defining n) (haar n) β P ∧
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (vec : HalfAlong (SU n) a →ₗ[ℂ] H) (T : H →L[ℂ] H), RealizesAlong a P vec T := by
  obtain ⟨P,l⟩ := exists_limit (defining n) (haar n) β
  exact ⟨P,l,l.along a⟩

end
end
end Theory.WilsonStrongCoupling
