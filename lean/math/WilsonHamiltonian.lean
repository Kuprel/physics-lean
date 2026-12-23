import math.WilsonKernel
import math.PositiveHeat
import math.StoneConverse

/-!
# The Hamiltonian of lattice Yang–Mills theory at fixed spacing

T is one step in time in an infinite-volume limit of the periodic lattices, with β > 0 and a
faithful representation of the gauge group. The physical states are the closed span of the
states of gauge invariant local observables (`physical`).

* T maps every state to a physical state, and it kills exactly the states orthogonal to them
  (`RealizesAlong.kernel`, `RealizesAlong.ker_eq`). So T is injective on the physical states.
* On the physical states T = e^(-A) for exactly one operator A (`RealizesAlong.hamiltonian`).
* A is self-adjoint and nonnegative, and the vacuum has energy zero. The lattice mass is the
  lowest energy above the vacuum. The Schrödinger equation of A has a unique unitary flow
  (`RealizesAlong.energy`).
* The connected correlation of a gauge invariant local observable with its later copies is
  strictly positive at all times, unless its state is a multiple of the vacuum
  (`RealizesAlong.never_zero`).

This holds in every limit and along every axis. The limit need not be unique and no gap is
assumed. The lattice spacing is fixed, time is one lattice step, and nothing is said about a
positive lower bound for the energy above the vacuum.
-/

set_option autoImplicit false

namespace Theory.WilsonVacuum
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.PositiveHeat (GeneratesOn)
open scoped InnerProductSpace ComplexConjugate
noncomputable section

/-! ## Physical states -/

section
variable [Extra]
variable {G : Type} [Group G] [TopologicalSpace G]

/-- The gauge invariant observables in a space of observables. -/
def invariant (V : Submodule ℂ C(Cell → G,ℂ)) : Submodule ℂ V where
  carrier := {F | GaugeInvariant F.1}
  zero_mem' := fun _ _ => rfl
  add_mem' a b := fun h x => congrArg₂ (· + ·) (a h x) (b h x)
  smul_mem' c _ a := fun h x => congrArg (c • ·) (a h x)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {V : Submodule ℂ C(Cell → G,ℂ)}

/-- The physical states: the closed span of the states of gauge invariant observables. -/
def physical (vec : V →ₗ[ℂ] H) : Submodule ℂ H := ((invariant V).map vec).topologicalClosure

theorem physical_mem (vec : V →ₗ[ℂ] H) {F : V} (i : GaugeInvariant F.1) : vec F ∈ physical vec :=
  Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem (show F ∈ invariant V from i))

instance [CompleteSpace H] (vec : V →ₗ[ℂ] H) : CompleteSpace (physical vec) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- A vector orthogonal to the gauge invariant observables is orthogonal to the physical
states. -/
theorem physical_orthogonal {vec : V →ₗ[ℂ] H} {ψ : H}
    (o : ∀ F, GaugeInvariant F.1 → ⟪vec F,ψ⟫_ℂ = 0) : ψ ∈ (physical vec)ᗮ := by
  rw [physical,Submodule.orthogonal_closure]
  refine (Submodule.mem_orthogonal _ _).mpr fun φ hφ => ?_
  obtain ⟨F,i,rfl⟩ := Submodule.mem_map.mp hφ
  exact o F i

/-- The physical states along an axis, read in the relabeled coordinates. -/
theorem physical_across (a : Axis) (vec : HalfAlong G a →ₗ[ℂ] H) :
    physical (vec ∘ₗ (across a).toLinearMap) = physical vec := by
  unfold physical
  congr 1
  refine Submodule.ext fun ψ => ⟨fun h => ?_,fun h => ?_⟩
  · obtain ⟨F,i,rfl⟩ := Submodule.mem_map.mp h
    exact ⟨across a F,across_regauge a i,rfl⟩
  obtain ⟨F,i,rfl⟩ := Submodule.mem_map.mp h
  obtain ⟨E,rfl⟩ := (across a).surjective F
  exact ⟨E,(across_invariant a E).mp i,rfl⟩

end

/-! ## One step on the physical states -/

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)} {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}

/-- One step leads to a physical state. -/
theorem Realizes.into {vec : Half G →ₗ[ℂ] H} (r : Realizes P vec T) (h : Limit R ν β P) (ψ : H) :
    T ψ ∈ physical vec := by
  have := h.prob
  refine r.dense.induction_on (p := fun ψ => T ψ ∈ physical vec) ψ
    ((Submodule.isClosed_topologicalClosure _).preimage T.continuous) fun F => ?_
  obtain ⟨E,i,e⟩ := r.averaged h.regauge F
  rw [e]
  exact physical_mem vec i

variable {a : Axis} {vec : HalfAlong G a →ₗ[ℂ] H}

theorem RealizesAlong.into (r : RealizesAlong a P vec T) (h : Limit R ν β P) (ψ : H) :
    T ψ ∈ physical vec := by
  rw [← physical_across]
  exact (r.here h).into h ψ

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem one_invariant (a : Axis) : GaugeInvariant (oneAlong (G := G) a).1 := fun _ _ => rfl

variable [Nonempty N]

/-- **The kernel of one step in time, along any axis.** For β > 0 and a faithful
representation, T ψ = 0 if and only if ψ is orthogonal to the states of all gauge invariant
local observables. -/
theorem RealizesAlong.kernel (r : RealizesAlong a P vec T) (h : Limit R ν β P) (hb : 0 < β)
    (faithful : Function.Injective R.ρ) (ψ : H) :
    T ψ = 0 ↔ ∀ F, GaugeInvariant F.1 → ⟪vec F,ψ⟫_ℂ = 0 := by
  refine ((r.here h).kernel h hb faithful ψ).trans ⟨fun o F i => ?_,fun o E i => ?_⟩
  · obtain ⟨E,rfl⟩ := (across a).surjective F
    exact o E ((across_invariant a E).mp i)
  exact o (across a E) (across_regauge a i)

/-- The kernel of T is the orthogonal complement of the physical states. -/
theorem RealizesAlong.ker_eq (r : RealizesAlong a P vec T) (h : Limit R ν β P) (hb : 0 < β)
    (faithful : Function.Injective R.ρ) : LinearMap.ker T.toLinearMap = (physical vec)ᗮ := by
  refine Submodule.ext fun ψ => ⟨fun z => physical_orthogonal
    ((r.kernel h hb faithful ψ).mp z),fun o => (r.kernel h hb faithful ψ).mpr fun F i => ?_⟩
  exact (Submodule.mem_orthogonal _ _).mp o _ (physical_mem vec i)

/-- **One step in time is injective on the physical states.** -/
theorem RealizesAlong.injective_on (r : RealizesAlong a P vec T) (h : Limit R ν β P)
    (hb : 0 < β) (faithful : Function.Injective R.ρ) {ψ : H} (m : ψ ∈ physical vec)
    (z : T ψ = 0) : ψ = 0 := by
  have o := physical_orthogonal ((r.kernel h hb faithful ψ).mp z)
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp o ψ m)

/-- The step is strictly positive on the physical states. -/
theorem RealizesAlong.strictly (r : RealizesAlong a P vec T) (h : Limit R ν β P) (hb : 0 < β)
    (faithful : Function.Injective R.ρ) {ψ : H} (m : ψ ∈ physical vec) (n : ψ ≠ 0) :
    0 < (⟪ψ,T ψ⟫_ℂ).re := by
  obtain ⟨S,s,e,_⟩ := PositiveStep.half (r.positive h hb.le)
  have a := PositiveStep.power_half s e ψ 1
  rw [pow_one,pow_one] at a
  rw [a,Complex.ofReal_re]
  refine pow_pos (norm_pos_iff.mpr fun z => n (r.injective_on h hb faithful m ?_)) 2
  rw [← e,mul_apply_eq_comp,z,map_zero]

/-- **Connected correlations of gauge invariant observables never vanish.** Let F be a gauge
invariant local observable whose state is not a multiple of the vacuum. Then its connected
correlation with its copy n steps later is positive for every n. -/
theorem RealizesAlong.never_zero (r : RealizesAlong a P vec T) (h : Limit R ν β P)
    (hb : 0 < β) (faithful : Function.Injective R.ρ) {F : HalfAlong G a} (i : GaugeInvariant F.1)
    (n : vec F ≠ ⟪vec (oneAlong a),vec F⟫_ℂ • vec (oneAlong a)) (k : ℕ) :
    0 < (connectedAlong a P F k).re := by
  let ψ := vec F - ⟪vec (oneAlong a),vec F⟫_ℂ • vec (oneAlong a)
  have m : ψ ∈ physical vec := Submodule.sub_mem _ (physical_mem vec i)
    (Submodule.smul_mem _ _ (physical_mem vec (one_invariant a)))
  have z : ψ ≠ 0 := sub_ne_zero.mpr n
  have p := r.positive h hb.le
  have e (k : ℕ) : connectedAlong a P F k = ⟪ψ,(T^k) ψ⟫_ℂ := by
    obtain ⟨E,rfl⟩ := (across a).surjective F
    rw [connected_across h,(r.here h).connected_excite]
    rfl
  simp only [e]
  have c1 : 0 < (⟪ψ,(T^1) ψ⟫_ℂ).re := by
    rw [pow_one]
    exact r.strictly h hb faithful m z
  -- two successive values are positive, and the correlations are log-convex
  have both : ∀ k, 0 < (⟪ψ,(T^k) ψ⟫_ℂ).re ∧ 0 < (⟪ψ,(T^(k+1)) ψ⟫_ℂ).re := by
    intro k
    induction k with
    | zero => exact ⟨c1.trans_le (PositiveStep.decreasing p r.norm ψ zero_le_one),c1⟩
    | succ k ih =>
      refine ⟨ih.2,?_⟩
      have a := PositiveStep.convex p ψ k
      exact pos_of_mul_pos_right ((pow_pos ih.2 2).trans_le a) ih.1.le
  exact (both k).1

/-! ## The Hamiltonian -/

/-- **Lattice Yang–Mills theory has a Hamiltonian at every β > 0.** For a faithful
representation there is exactly one operator A on the physical states with T = e^(-A). This
holds in every infinite-volume limit of the periodic lattices and along every axis. -/
theorem RealizesAlong.hamiltonian (r : RealizesAlong a P vec T) (h : Limit R ν β P)
    (hb : 0 < β) (faithful : Function.Injective R.ρ) :
    ∃! A : physical vec →ₗ.[ℂ] physical vec, GeneratesOn A T :=
  PositiveHeat.generates_on (r.positive h hb.le) r.norm (r.into h)
    fun _ m z => r.injective_on h hb faithful m z

omit [Nonempty N] in
/-- **The properties of the Hamiltonian.** It is self-adjoint and nonnegative, and the vacuum
has energy zero. Its lowest energy above the vacuum is the lattice mass, measured on all local
observables: for every real m the bound T ≤ e^(-m) off the vacuum is equivalent to A ≥ m off
the vacuum. There is exactly one unitary flow with this generator, the time evolution
e^(-itA). -/
theorem RealizesAlong.energy (r : RealizesAlong a P vec T) (h : Limit R ν β P)
    {A : physical vec →ₗ.[ℂ] physical vec} (g : GeneratesOn A T) :
    IsSelfAdjoint A ∧
      (∀ x y : physical vec, (x,y) ∈ A.graph → 0 ≤ (⟪x,y⟫_ℂ).re) ∧
      ((⟨vec (oneAlong a),physical_mem vec (one_invariant a)⟩ : physical vec),0) ∈ A.graph ∧
      (∀ m : ℝ, (∀ ψ, ⟪vec (oneAlong a),ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ Real.exp (-m) * ‖ψ‖) ↔
        ∀ x y : physical vec, (x,y) ∈ A.graph → ⟪vec (oneAlong a),(x : H)⟫_ℂ = 0 →
          m * ‖x‖^2 ≤ (⟪x,y⟫_ℂ).re) ∧
      ∃! U : Stone.Flow (physical vec), Stone.generator U = A :=
  let Ω : physical vec := ⟨vec (oneAlong a),physical_mem vec (one_invariant a)⟩
  ⟨g.self_adjoint,fun _ _ k => g.nonneg r.norm k,g.vacuum (Ω := Ω) r.unit r.fixed r.norm,
    fun m => g.mass_iff (Ω := Ω) r.unit r.fixed r.self r.norm (r.into h) m,
    (StoneConverse.stone_iff A).mp g.self_adjoint⟩

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [BorelSpace G] in
/-- If T ≤ e^(-m) off the vacuum, then the Hamiltonian has no spectrum between 0 and m. -/
theorem RealizesAlong.clear (r : RealizesAlong a P vec T)
    {A : physical vec →ₗ.[ℂ] physical vec} (g : GeneratesOn A T) {m : ℝ}
    (b : ∀ ψ, ⟪vec (oneAlong a),ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ Real.exp (-m) * ‖ψ‖) :
    ∀ s ∈ Set.Ioo 0 m, (s:ℂ) ∉ EuclideanGap.spectrum A :=
  g.clear (Ω := (⟨vec (oneAlong a),physical_mem vec (one_invariant a)⟩ : physical vec))
    r.unit r.fixed r.norm b

end

/-! ## Bounds in four dimensions -/

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)} {H : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
  {a : Axis} {vec : HalfAlong G a →ₗ[ℂ] H}

/-- **An upper bound for the lowest energy above the vacuum, at every β > 0.** It holds for
every representation which is not trivial. -/
theorem RealizesAlong.energy_le (r : RealizesAlong a P vec T) (h : Limit R ν β P) (hb : 0 < β)
    (hr : ∃ g, R.ρ g ≠ 1) {A : physical vec →ₗ.[ℂ] physical vec} (g : GeneratesOn A T) {m : ℝ}
    (b : ∀ x y : physical vec, (x,y) ∈ A.graph → ⟪vec (oneAlong a),(x : H)⟫_ℂ = 0 →
      m * ‖x‖^2 ≤ (⟪x,y⟫_ℂ).re) :
    m ≤ 140 * β + 4 * Real.log (1/β) + Real.log (49152 * (Fintype.card N : ℝ)^10) :=
  r.mass_le h hb hr fun F _ o => ((r.energy h g).2.2.2.1 m).mpr b (vec F) o

/-- **The gap of the Hamiltonian at strong coupling.** For 0 < β ≤ 1/1152 every energy above
the vacuum is at least log(1/β) - log 576, and there is no spectrum below that except zero. -/
theorem RealizesAlong.strong_energy (r : RealizesAlong a P vec T) (h : Limit R ν β P)
    (hb : 0 < β) (hs : β ≤ 1/1152) {A : physical vec →ₗ.[ℂ] physical vec}
    (g : GeneratesOn A T) :
    (∀ x y : physical vec, (x,y) ∈ A.graph → ⟪vec (oneAlong a),(x : H)⟫_ℂ = 0 →
      (Real.log (1/β) - Real.log 576) * ‖x‖^2 ≤ (⟪x,y⟫_ℂ).re) ∧
    ∀ s ∈ Set.Ioo 0 (Real.log (1/β) - Real.log 576), (s:ℂ) ∉ EuclideanGap.spectrum A := by
  have e : 576*β = Real.exp (-(Real.log (1/β) - Real.log 576)) := by
    rw [one_div,Real.log_inv,neg_sub,sub_neg_eq_add,Real.exp_add,Real.exp_log (by norm_num),
      Real.exp_log hb]
  have b := r.strong_rate h hb.le hs
  rw [e] at b
  exact ⟨((r.energy h g).2.2.2.1 _).mp b,r.clear g b⟩

end
end
end Theory.WilsonVacuum
