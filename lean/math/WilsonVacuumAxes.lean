import math.WilsonMassBound
import math.WilsonVacuum

/-!
# The four directions of the lattice are equivalent

Relabeling the axes of a periodic lattice preserves the Wilson law at every real β. A
plaquette whose two directions change order is traversed backwards, and its real trace
stays the same. So every infinite-volume limit is invariant under relabeling (`Limit.turn`).

The transfer operator was built for time along axis zero. `RealizesAlong` is the same
construction for time along any axis, written out without reference to a relabeling.
`Limit.along` gives existence at every coupling, and `RealizesAlong.here` moves every
statement about axis zero to the chosen axis. In particular the lattice mass is the same in
all four directions, at every real β (`RealizesAlong.same_mass`).
-/

set_option autoImplicit false

namespace Theory.WilsonVacuum
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open scoped InnerProductSpace ComplexConjugate
noncomputable section

/-! ## Sums over planes -/

/-- The six planes of four dimensions. -/
theorem plane_sum (g : Axis → Axis → ℝ) : ∑ p : Plane, g p.val.1 p.val.2 =
    g 0 1 + g 0 2 + g 0 3 + g 1 2 + g 1 3 + g 2 3 := by
  have h : (Finset.univ : Finset Plane) = {⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,
      ⟨(0,3),by decide⟩,⟨(1,2),by decide⟩,⟨(1,3),by decide⟩,⟨(2,3),by decide⟩} := by decide
  rw [h]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

/-- A symmetric function has the same sum over planes after a relabeling of the axes. -/
theorem plane_turn [Extra] (g : Axis → Axis → ℝ) (h : ∀ i j, g i j = g j i) (σ : Equiv.Perm Axis) :
    ∑ p : Plane, g (σ p.val.1) (σ p.val.2) = ∑ p : Plane, g p.val.1 p.val.2 := by
  have double (f : Axis → Axis → ℝ) (s : ∀ i j, f i j = f j i) :
      2 * ∑ p : Plane, f p.val.1 p.val.2 = ∑ i, ∑ j, f i j - ∑ i, f i i := by
    have up : ∑ p : Plane, f p.val.1 p.val.2 = ∑ i, ∑ j, if i < j then f i j else 0 := by
      rw [← Fintype.sum_prod_type fun p : Axis × Axis => if p.1 < p.2 then f p.1 p.2 else 0,
        ← Finset.sum_filter]
      exact (Finset.sum_subtype _ (by simp) fun p : Axis × Axis => f p.1 p.2).symm
    have down : ∑ i, ∑ j, (if i < j then f i j else 0) = ∑ i, ∑ j, if j < i then f i j else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [s j i]
    have diag : ∑ i, f i i = ∑ i, ∑ j, if i = j then f i j else 0 := by simp
    have all : ∑ i, ∑ j, f i j = ∑ i, ∑ j, (if i < j then f i j else 0) +
        ∑ i, ∑ j, (if j < i then f i j else 0) + ∑ i, ∑ j, if i = j then f i j else 0 := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with h | h | h
      · simp [h,h.ne,h.asymm]
      · simp [h]
      simp [h,h.ne',h.asymm]
    linarith only [up,down,diag,all]
  have a := double (fun i j => g (σ i) (σ j)) fun i j => h _ _
  have b := double g h
  have c : ∑ i, ∑ j, g (σ i) (σ j) = ∑ i, ∑ j, g i j := by
    rw [← Equiv.sum_comp σ fun i => ∑ j, g i j]
    exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ fun j => g (σ i) j
  have d : ∑ i, g (σ i) (σ i) = ∑ i, g i i := Equiv.sum_comp σ fun i => g i i
  linarith only [a,b,c,d]

/-! ## Relabeling the axes -/

section
variable [Extra]
variable {A G : Type}

/-- The configuration after the axes are relabeled by σ. -/
def turn (σ : Equiv.Perm Axis) (x : (Axis → A) × Axis → G) : (Axis → A) × Axis → G :=
  fun e => x (e.1 ∘ σ,σ.symm e.2)

/-- The relabeling of links behind `turn`. -/
def relabel (σ : Equiv.Perm Axis) : (Axis → A) × Axis ≃ (Axis → A) × Axis where
  toFun e := (e.1 ∘ σ,σ.symm e.2)
  invFun e := (e.1 ∘ σ.symm,σ e.2)
  left_inv e := Prod.ext (funext fun a => by simp) (by simp)
  right_inv e := Prod.ext (funext fun a => by simp) (by simp)

theorem unroll_turn (L : ℕ) (σ : Equiv.Perm Axis) (x : Link L → G) :
    unroll L (turn σ x) = turn σ (unroll L x) := rfl

theorem turn_regauge [Group G] (σ : Equiv.Perm Axis) (h : (Axis → ℤ) → G) (x : Cell → G) :
    turn σ (regauge h x) = regauge (fun v => h (v ∘ σ)) (turn σ x) := by
  funext e
  have k : e.1 ∘ σ + unit (σ.symm e.2) = (e.1 + unit e.2) ∘ σ := by
    funext j
    simp only [Pi.add_apply,Function.comp_apply,unit,Pi.single_apply]
    exact congrArg (e.1 (σ j) + ·) (if_congr (by rw [Equiv.eq_symm_apply]) rfl rfl)
  simp only [turn,regauge_apply]
  rw [k]

theorem turn_cont [TopologicalSpace G] (σ : Equiv.Perm Axis) :
    Continuous (turn (A := A) (G := G) σ) :=
  continuous_pi fun _ => continuous_apply _

/-- Exchange of axis zero with the axis a. -/
abbrev swap (a : Axis) : Equiv.Perm Axis := Equiv.swap 0 a

theorem turn_turn (a : Axis) (x : (Axis → A) × Axis → G) :
    turn (swap a) (turn (swap a) x) = x := by
  funext e
  refine congrArg x (Prod.ext (funext fun k => ?_) ?_)
  · simp
  simp

end

section
variable [Extra]
variable {L : ℕ} {G : Type} [Group G]

/-- Product of links around the square at v with sides in directions i and j. -/
def corner (x : Link L → G) (v : Site L) (i j : Axis) : G :=
  x (v,i) * (x (v + side L i,j) * ((x (v + side L j,i))⁻¹ * (x (v,j))⁻¹))

theorem corner_flip (x : Link L → G) (v : Site L) (i j : Axis) :
    corner x v j i = (corner x v i j)⁻¹ := by
  simp [corner,mul_assoc]

theorem side_turn (σ : Equiv.Perm Axis) (i : Axis) : side L i ∘ σ = side L (σ.symm i) := by
  funext k
  simp only [side,Function.comp_apply,Pi.single_apply]
  exact if_congr (by rw [Equiv.eq_symm_apply]) rfl rfl

theorem corner_turn (σ : Equiv.Perm Axis) (x : Link L → G) (v : Site L) (i j : Axis) :
    corner (turn σ x) v i j = corner x (v ∘ σ) (σ.symm i) (σ.symm j) := by
  have h (k : Axis) : (v + side L k) ∘ σ = v ∘ σ + side L (σ.symm k) := by
    rw [← side_turn]
    rfl
  simp only [corner,turn,h]

variable [NeZero L] {N : Type} [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] (R : Colour G N) (ν : Measure G)
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
theorem energy_turn (β : ℝ) (σ : Equiv.Perm Axis) (x : Link L → G) :
    ∑ p, WilsonMirror.energy R β p (turn σ x) = ∑ p, WilsonMirror.energy R β p x := by
  let g (i j : Axis) : ℝ := ∑ v : Site L, β * (1 - R.trace (corner x v i j))
  have s (i j) : g i j = g j i :=
    Finset.sum_congr rfl fun v _ => by rw [corner_flip x v j i,R.inverse]
  have e (y : Link L → G) : ∑ p, WilsonMirror.energy R β p y =
      ∑ q : Plane, ∑ v : Site L, β * (1 - R.trace (corner y v q.val.1 q.val.2)) :=
    Fintype.sum_prod_type_right _
  rw [e,e]
  refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (plane_turn g s σ.symm)
  simp only [corner_turn]
  exact (σ.symm.arrowCongr (Equiv.refl (ZMod L))).sum_comp
    fun v => β * (1 - R.trace (corner x v (σ.symm q.val.1) (σ.symm q.val.2)))

/-- The Wilson law on a torus is invariant under every relabeling of the axes. -/
theorem turn_law (β : ℝ) (σ : Equiv.Perm Axis) :
    MeasurePreserving (turn σ) (law R ν L β) (law R ν L β) := by
  have k := WilsonResampling.rearrange_haar ν (relabel (A := ZMod L) σ)
  rw [WilsonMirror.law_eq]
  refine WilsonResampling.tilt_preserving _ _ ⟨turn σ,turn_cont σ⟩ k fun x => ?_
  exact congrArg (fun t : ℝ => Real.exp (-t)) (energy_turn R β σ x)

end

/-! ## The half space along any axis -/

section
variable [Extra]
variable {G : Type}

/-- Reversal of the axis a. Links along a are inverted. -/
def reflectAlong [Group G] (a : Axis) (x : Cell → G) : Cell → G := fun e =>
  if e.2 = a then (x (Function.update e.1 a (-(e.1 a) - 1),e.2))⁻¹
  else x (Function.update e.1 a (-(e.1 a)),e.2)

theorem update_swap (v : Axis → ℤ) (a : Axis) (t : ℤ) :
    Function.update (v ∘ swap a) 0 t ∘ swap a = Function.update v a t := by
  funext k
  have h : swap a k = 0 ↔ k = a := by
    rw [Equiv.swap_apply_eq_iff,Equiv.swap_apply_left]
  by_cases e : k = a
  · simp [e]
  rw [Function.comp_apply,Function.update_of_ne (h.not.mpr e),Function.update_of_ne e]
  simp

theorem reflect_turn [Group G] (a : Axis) (x : Cell → G) :
    turn (swap a) (reflect (turn (swap a) x)) = reflectAlong a x := by
  funext e
  have h : swap a e.2 = 0 ↔ e.2 = a := by
    rw [Equiv.swap_apply_eq_iff,Equiv.swap_apply_left]
  have k (t : ℤ) : turn (swap a) x (Function.update (e.1 ∘ swap a) 0 t,swap a e.2) =
      x (Function.update e.1 a t,e.2) := by
    refine congrArg x (Prod.ext (update_swap e.1 a t) ?_)
    simp
  change (if swap a e.2 = 0 then (turn (swap a) x (Function.update (e.1 ∘ swap a) 0
      (if swap a e.2 = 0 then -(e.1 (swap a 0)) - 1 else -(e.1 (swap a 0))),swap a e.2))⁻¹
    else turn (swap a) x (Function.update (e.1 ∘ swap a) 0
      (if swap a e.2 = 0 then -(e.1 (swap a 0)) - 1 else -(e.1 (swap a 0))),swap a e.2)) = _
  rw [k,Equiv.swap_apply_left]
  unfold reflectAlong
  by_cases q : e.2 = a
  · simp only [ite_eq_left (h.mpr q),ite_eq_left q]
  simp only [ite_eq_right (h.not.mpr q),ite_eq_right q]

theorem shift_turn (a : Axis) (n : ℤ) (x : Cell → G) :
    turn (swap a) (shift (Pi.single 0 n) (turn (swap a) x)) = shift (Pi.single a n) x := by
  funext e
  refine congrArg x (Prod.ext (funext fun k => ?_) ?_)
  · by_cases h : k = a
    · subst h
      simp
    have q : swap a k ≠ 0 := fun u => h (by
      rwa [Equiv.swap_apply_eq_iff,Equiv.swap_apply_left] at u)
    simp [h,q]
  simp

variable (G) [TopologicalSpace G]

/-- Continuous complex observables of finitely many links with nonnegative coordinate along a. -/
def HalfAlong (a : Axis) : Submodule ℂ C(Cell → G,ℂ) where
  carrier := {F | ∃ s : Finset Cell, (∀ e ∈ s, 0 ≤ e.1 a) ∧
    ∀ x y, (∀ e ∈ s, x e = y e) → F x = F y}
  zero_mem' := ⟨∅,by simp,fun _ _ _ => rfl⟩
  add_mem' := by
    classical
    rintro F E ⟨s,hs,hF⟩ ⟨t,ht,hE⟩
    refine ⟨s ∪ t,fun e he => (Finset.mem_union.mp he).elim (hs e) (ht e),fun x y h => ?_⟩
    exact congrArg₂ (· + ·) (hF x y fun e he => h e (Finset.mem_union_left _ he))
      (hE x y fun e he => h e (Finset.mem_union_right _ he))
  smul_mem' := by
    rintro c F ⟨s,hs,hF⟩
    exact ⟨s,hs,fun x y h => congrArg (c • ·) (hF x y h)⟩

variable {G}

/-- The constant observable. -/
def oneAlong (a : Axis) : HalfAlong G a := ⟨1,∅,by simp,fun _ _ _ => rfl⟩

/-- The same observable one step later along a. -/
def laterAlong (a : Axis) : HalfAlong G a →ₗ[ℂ] HalfAlong G a where
  toFun F := ⟨F.1.comp (shiftMap (Pi.single a 1)),by
    classical
    obtain ⟨s,hs,h⟩ := F.2
    refine ⟨s.image fun e => (e.1 + Pi.single a 1,e.2),fun e he => ?_,fun x y q => ?_⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      have := hs i hi
      simp only [Pi.add_apply,Pi.single_eq_same]
      omega
    exact h _ _ fun e he => q _ (Finset.mem_image_of_mem _ he)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem turned_mem {a b : Axis} {F : C(Cell → G,ℂ)}
    (h : ∃ s : Finset Cell, (∀ e ∈ s, 0 ≤ e.1 (swap a b)) ∧
      ∀ x y, (∀ e ∈ s, x e = y e) → F x = F y) :
    ∃ s : Finset Cell, (∀ e ∈ s, 0 ≤ e.1 b) ∧ ∀ x y, (∀ e ∈ s, x e = y e) →
      F.comp ⟨turn (swap a),turn_cont _⟩ x = F.comp ⟨turn (swap a),turn_cont _⟩ y := by
  classical
  obtain ⟨s,hs,u⟩ := h
  refine ⟨s.image (relabel (swap a)),fun e he => ?_,fun x y q => ?_⟩
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    exact hs i hi
  exact u _ _ fun e he => q _ (Finset.mem_image_of_mem (relabel (swap a)) he)

/-- Relabeling identifies the half space along axis zero with the one along a. -/
def across (a : Axis) : Half G ≃ₗ[ℂ] HalfAlong G a where
  toFun F := ⟨F.1.comp ⟨turn (swap a),turn_cont _⟩,
    turned_mem (b := a) (by rw [Equiv.swap_apply_right]; exact F.2)⟩
  invFun F := ⟨F.1.comp ⟨turn (swap a),turn_cont _⟩,
    turned_mem (b := 0) (by rw [Equiv.swap_apply_left]; exact F.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv F := Subtype.ext (ContinuousMap.ext fun x => congrArg F.1 (turn_turn a x))
  right_inv F := Subtype.ext (ContinuousMap.ext fun x => congrArg F.1 (turn_turn a x))

theorem across_apply (a : Axis) (F : Half G) (x : Cell → G) :
    (across a F).1 x = F.1 (turn (swap a) x) := rfl

theorem across_later (a : Axis) (F : Half G) :
    across a (later F) = laterAlong a (across a F) := by
  refine Subtype.ext (ContinuousMap.ext fun x => congrArg F.1 ?_)
  change shift (Pi.single 0 1) (turn (swap a) x) = turn (swap a) (shift (Pi.single a 1) x)
  rw [← shift_turn a 1 x,turn_turn]

theorem across_one (a : Axis) : across a (one : Half G) = oneAlong a := rfl

theorem across_regauge [Group G] (a : Axis) {F : Half G} (i : GaugeInvariant F.1) :
    GaugeInvariant (across a F).1 := by
  intro h x
  change F.1 (turn (swap a) (regauge h x)) = F.1 (turn (swap a) x)
  rw [turn_regauge,i]

end

/-! ## Transfer operators along any axis -/

section
variable [Extra]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- A Hilbert space and an operator T for time along the axis a. The fields say that the
observables of the half space are dense, that the inner product is the reflected mean, and
that T is one step in time. The constant observable is the vacuum. -/
structure RealizesAlong (a : Axis) (P : Measure (Cell → G)) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (vec : HalfAlong G a →ₗ[ℂ] H) (T : H →L[ℂ] H) :
    Prop where
  dense : DenseRange vec
  pairing : ∀ F E, ⟪vec F,vec E⟫_ℂ = ∫ x, conj (F.1 (reflectAlong a x)) * E.1 x ∂P
  step : ∀ F, T (vec F) = vec (laterAlong a F)
  self : IsSelfAdjoint T
  norm : ‖T‖ ≤ 1
  unit : ‖vec (oneAlong a)‖ = 1
  fixed : T (vec (oneAlong a)) = vec (oneAlong a)

variable [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G]
  {P : Measure (Cell → G)} {a : Axis} {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}

theorem pairing_turn (a : Axis) (F E : Half G) :
    ∫ x, conj (F.1 (reflect x)) * E.1 x ∂P.map (turn (swap a)) =
      ∫ x, conj ((across a F).1 (reflectAlong a x)) * (across a E).1 x ∂P := by
  have c := reflect_cont (G := G)
  have d := turn_cont (A := ℤ) (G := G) (swap a)
  rw [integral_map d.measurable.aemeasurable
    (f := fun x => conj (F.1 (reflect x)) * E.1 x) (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [across_apply,← reflect_turn,turn_turn]

/-- A transfer operator along a is one along axis zero for the relabeled state. -/
theorem RealizesAlong.turned {vec : HalfAlong G a →ₗ[ℂ] H} (r : RealizesAlong a P vec T) :
    Realizes (P.map (turn (swap a))) (vec ∘ₗ (across a).toLinearMap) T where
  dense := by
    have e : Set.range (vec ∘ₗ (across a).toLinearMap) = Set.range vec :=
      (across a).surjective.range_comp vec
    exact (congrArg Dense e).mpr r.dense
  pairing F E := (r.pairing _ _).trans (pairing_turn a F E).symm
  step F := (r.step _).trans (congrArg vec (across_later a F).symm)
  self := r.self
  norm := r.norm
  unit := r.unit
  fixed := r.fixed

theorem Realizes.along {vec : Half G →ₗ[ℂ] H} (r : Realizes (P.map (turn (swap a))) vec T) :
    RealizesAlong a P (vec ∘ₗ (across a).symm.toLinearMap) T := by
  have s (F : HalfAlong G a) : across a ((across a).symm F) = F := (across a).apply_symm_apply F
  have o : (across a).symm (oneAlong a) = (one : Half G) := by
    rw [← across_one,LinearEquiv.symm_apply_apply]
  refine ⟨?_,fun F E => ?_,fun F => ?_,r.self,r.norm,?_,?_⟩
  · have e : Set.range (vec ∘ₗ (across a).symm.toLinearMap) = Set.range vec :=
      (across a).symm.surjective.range_comp vec
    exact (congrArg Dense e).mpr r.dense
  · have k := (r.pairing ((across a).symm F) ((across a).symm E)).trans (pairing_turn a _ _)
    rwa [s,s] at k
  · refine (r.step _).trans (congrArg vec ((across a).injective ?_))
    change across a (later ((across a).symm F)) = across a ((across a).symm (laterAlong a F))
    rw [across_later,s,s]
  · change ‖vec ((across a).symm (oneAlong a))‖ = 1
    rw [o,r.unit]
  change T (vec ((across a).symm (oneAlong a))) = vec ((across a).symm (oneAlong a))
  rw [o,r.fixed]

end

/-! ## Limits of the periodic lattices -/

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- Every infinite-volume limit is invariant under every relabeling of the axes. -/
theorem Limit.turn (h : Limit R ν β P) (σ : Equiv.Perm Axis) :
    MeasurePreserving (WilsonVacuum.turn σ) P P := by
  have p := h.prob
  have c := turn_cont (A := ℤ) (G := G) σ
  obtain ⟨l,_,_,t⟩ := h.tends
  refine preserve c fun f => ?_
  refine tendsto_nhds_unique (t (f.comp ⟨_,c⟩)) ((t f).congr fun n => ?_)
  have k := turn_law (L := 2*n+1+1) R ν β σ
  have i := integral_map (μ := law R ν (2*n+1+1) β) k.measurable.aemeasurable
    (f := fun x => f (unroll _ x)) (f.continuous.comp (unroll_cont _)).aestronglyMeasurable
  rw [k.map_eq] at i
  rw [torus_integral,torus_integral,i]
  rfl

/-- **A transfer operator in every direction, at every coupling.** -/
theorem Limit.along (h : Limit R ν β P) (a : Axis) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (vec : HalfAlong G a →ₗ[ℂ] H) (T : H →L[ℂ] H), RealizesAlong a P vec T := by
  obtain ⟨H,_,_,_,vec,T,r⟩ := h.reflective.realize
  rw [← (h.turn (swap a)).map_eq] at r
  exact ⟨H,_,_,_,_,T,r.along⟩

section
variable {a b : Axis} {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {vec : HalfAlong G a →ₗ[ℂ] H} {T : H →L[ℂ] H} {vec' : HalfAlong G b →ₗ[ℂ] K} {S : K →L[ℂ] K}

/-- The operator along a is the operator along axis zero, for observables read in the
relabeled coordinates. -/
theorem RealizesAlong.here (r : RealizesAlong a P vec T) (h : Limit R ν β P) :
    Realizes P (vec ∘ₗ (across a).toLinearMap) T := by
  have t := r.turned
  rwa [(h.turn (swap a)).map_eq] at t

/-- **The lattice mass is the same in all four directions, at every coupling.** A bound q for
the operator along a, off the vacuum, is a bound for the operator along b. -/
theorem RealizesAlong.same_mass (r : RealizesAlong a P vec T) (s : RealizesAlong b P vec' S)
    (h : Limit R ν β P) {q : ℝ} (hq : 0 ≤ q) :
    (∀ ψ, ⟪vec (oneAlong a),ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ q * ‖ψ‖) ↔
      ∀ ψ, ⟪vec' (oneAlong b),ψ⟫_ℂ = 0 → ‖S ψ‖ ≤ q * ‖ψ‖ :=
  ((r.here h).gap_iff hq).trans ((s.here h).gap_iff hq).symm

end

end

/-! ## Bounds in four dimensions -/

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
variable [Nonempty N] {a : Axis} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {vec : HalfAlong G a →ₗ[ℂ] H} {T : H →L[ℂ] H}

/-- The mass gap is finite in every direction at every β > 0. The surviving state comes from
a gauge invariant local observable. -/
theorem RealizesAlong.finite_gap (r : RealizesAlong a P vec T) (h : Limit R ν β P) (hβ : 0 < β)
    (hr : ∃ g, R.ρ g ≠ 1) :
    ∃ F, GaugeInvariant F.1 ∧ ⟪vec (oneAlong a),vec F⟫_ℂ = 0 ∧ T (vec F) ≠ 0 := by
  obtain ⟨F,i,o,z⟩ := (r.here h).finite_gap h hβ hr
  exact ⟨across a F,across_regauge a i,o,z⟩

/-- The explicit bound on the lattice mass, in every direction. It holds already for the mass
measured on gauge invariant local observables. -/
theorem RealizesAlong.mass_le (r : RealizesAlong a P vec T) (h : Limit R ν β P) (hβ : 0 < β)
    (hr : ∃ g, R.ρ g ≠ 1) {m : ℝ}
    (g : ∀ F, GaugeInvariant F.1 → ⟪vec (oneAlong a),vec F⟫_ℂ = 0 →
      ‖T (vec F)‖ ≤ Real.exp (-m) * ‖vec F‖) :
    m ≤ 140 * β + 4 * Real.log (1/β) + Real.log (49152 * (Fintype.card N : ℝ)^10) :=
  (r.here h).mass_le h hβ hr fun F i o => g (across a F) (across_regauge a i) o

/-- At strong coupling T has norm at most 576 β away from the vacuum, in every direction. -/
theorem RealizesAlong.strong_rate (r : RealizesAlong a P vec T) (h : Limit R ν β P)
    (hb : 0 ≤ β) (hs : β ≤ 1/1152) :
    ∀ ψ, ⟪vec (oneAlong a),ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ 576*β * ‖ψ‖ := by
  have t := r.here h
  rw [h.unique hb hs] at t
  exact t.strong_rate R ν hb hs

/-- At strong coupling the mass gap is at least log 2 in every direction. -/
theorem RealizesAlong.strong (r : RealizesAlong a P vec T) (h : Limit R ν β P) (hb : 0 ≤ β)
    (hs : β ≤ 1/1152) : ∀ ψ, ⟪vec (oneAlong a),ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ 1/2 * ‖ψ‖ := fun ψ o =>
  (r.strong_rate h hb hs ψ o).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hs]) (norm_nonneg _))

/-- **The lattice mass grows like log(1/β) as β → 0.** For 0 < β ≤ 1/1152 it is at least
log(1/β) - log 576, and at most 4 log(1/β) plus a bounded term. The lower bound covers all
states, and the upper bound needs only gauge invariant local observables. -/
theorem RealizesAlong.mass_between (r : RealizesAlong a P vec T) (h : Limit R ν β P)
    (hβ : 0 < β) (hs : β ≤ 1/1152) (hr : ∃ g, R.ρ g ≠ 1) :
    (∀ ψ, ⟪vec (oneAlong a),ψ⟫_ℂ = 0 →
      ‖T ψ‖ ≤ Real.exp (-(Real.log (1/β) - Real.log 576)) * ‖ψ‖) ∧
    ∀ m : ℝ, (∀ F, GaugeInvariant F.1 → ⟪vec (oneAlong a),vec F⟫_ℂ = 0 →
        ‖T (vec F)‖ ≤ Real.exp (-m) * ‖vec F‖) →
      m ≤ 140 * β + 4 * Real.log (1/β) + Real.log (49152 * (Fintype.card N : ℝ)^10) := by
  refine ⟨fun ψ o => ?_,fun m g => r.mass_le h hβ hr g⟩
  have e : Real.exp (-(Real.log (1/β) - Real.log 576)) = 576*β := by
    rw [one_div,Real.log_inv,neg_sub,sub_neg_eq_add,Real.exp_add,Real.exp_log (by norm_num),
      Real.exp_log hβ]
  rw [e]
  exact r.strong_rate h hβ.le hs ψ o

end
end
end Theory.WilsonVacuum
