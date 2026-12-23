import math.WilsonInfiniteLocal

/-!
# Wilson theory on the infinite lattice for small β

For 0 ≤ β ≤ 1/1152 the periodic Wilson laws converge as the period grows.
`exists_state` gives the limit, a probability measure on configurations of
the links of ℤ⁴. It is translation invariant (`shift_state`) and its time
correlations decay exponentially (`cluster`). The factor per time step can be
taken to be 576 β when β > 0 (`cluster_rate`). `gibbs_unique` says it is the
only measure whose single-link conditional averages have the Wilson form.

Two measures with the same conditional averages inside a box of radius m
differ on a fixed local observable by at most a constant times 2^(-m). All
the results follow from that comparison. The statements concern the lattice
theory at fixed small β. No continuum limit is taken.
-/
set_option autoImplicit false
namespace Theory.WilsonInfinite
open Filter Topology MeasureTheory Real Finset Theory.WilsonTransfer Theory.WilsonLocal
noncomputable section

/-! ## Local observables are dense -/

section
variable [Extra]
variable {G : Type} [TopologicalSpace G]

/-- Replace the links outside s by the identity. -/
def trunc [One G] (s : Finset Cell) (x : Cell → G) : Cell → G := fun e => if e ∈ s then x e else 1

theorem trunc_cont [One G] (s : Finset Cell) : Continuous (trunc (G := G) s) := by
  refine continuous_pi fun e => ?_
  by_cases h : e ∈ s
  · simpa only [trunc,h,if_true] using continuous_apply e
  simpa only [trunc,h,if_false] using continuous_const

theorem uses_dense [Group G] [CompactSpace G] (f : C(Cell → G,ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset Cell) (g : C(Cell → G,ℝ)), Uses s g ∧ ∀ x, |f x - g x| ≤ ε := by
  have loc (x₀ : Cell → G) : ∃ I : Finset Cell, ∃ V ∈ 𝓝 x₀,
      ∀ x ∈ V, ∀ s, I ⊆ s → |f x - f (trunc s x)| ≤ ε := by
    let W : Set (Cell → G) := {x | |f x - f x₀| < ε/2}
    have o : IsOpen W := isOpen_lt ((f.continuous.sub continuous_const).abs) continuous_const
    have m : x₀ ∈ W := by
      change |f x₀ - f x₀| < ε/2
      rw [sub_self,abs_zero]
      exact half_pos hε
    obtain ⟨I,u,hu,sub⟩ := isOpen_pi_iff.mp o x₀ m
    refine ⟨I,(I : Set Cell).pi u,(isOpen_set_pi I.finite_toSet fun a ha =>
      (hu a ha).1).mem_nhds (fun a ha => (hu a ha).2),fun x hx s hs => ?_⟩
    have a : |f x - f x₀| < ε/2 := sub hx
    have b : |f (trunc s x) - f x₀| < ε/2 := sub fun e he => by
      have h : trunc s x e = x e := if_pos (hs he)
      rw [h]
      exact hx e he
    rw [abs_sub_comm] at b
    exact (abs_sub_le _ (f x₀) _).trans (by linarith only [a,b])
  choose I V hV h using loc
  obtain ⟨t,_,ht⟩ := isCompact_univ.elim_nhds_subcover V (fun x _ => hV x)
  refine ⟨t.biUnion I,f.comp ⟨trunc (t.biUnion I),trunc_cont _⟩,fun x y e => ?_,fun x => ?_⟩
  · refine congrArg f (funext fun i => ?_)
    change (if i ∈ t.biUnion I then x i else 1) = if i ∈ t.biUnion I then y i else 1
    split
    · next hi => exact e i hi
    rfl
  obtain ⟨y,hy,hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact h y x hx _ (subset_biUnion_of_mem I hy)

end

/-! ## The periodic laws read on ℤ^d -/

section
variable [Extra]
variable (L : ℕ)

def wrapSite (v : Axis → ℤ) : Site L := fun a => (v a : ZMod L)

theorem wrap_add (v : Axis → ℤ) (k : Axis) : wrapSite L (v + unit k) = wrapSite L v + side L k := by
  funext a
  by_cases h : a = k
  · subst h
    simp [wrapSite,unit,side]
  simp [wrapSite,unit,side,h]

theorem wrap_sub (v : Axis → ℤ) (k : Axis) : wrapSite L (v - unit k) = wrapSite L v - side L k :=
  eq_sub_of_add_eq (by rw [← wrap_add,sub_add_cancel])

theorem side_ne {L : ℕ} (hL : 2 ≤ L) (k : Axis) : side L k ≠ 0 := by
  intro h
  have : Fact (1 < L) := ⟨hL⟩
  simpa [side] using congrFun h k

/-- Links in a box are distinct on a torus wider than the box. -/
theorem wrap_inj {m : ℕ} (h : 2*m < L) : Set.InjOn (wrap L) (box m : Finset Cell) := by
  intro i hi j hj e
  have hi := mem_box.mp (mem_coe.mp hi)
  have hj := mem_box.mp (mem_coe.mp hj)
  refine Prod.ext (funext fun a => ?_) (congrArg (fun q : Link L => q.2) e)
  have d := (ZMod.intCast_eq_intCast_iff_dvd_sub (i.1 a) (j.1 a) L).mp
    (congrFun (congrArg Prod.fst e) a)
  have x := coord_le i a
  have y := coord_le j a
  have z := Int.eq_zero_of_abs_lt_dvd d (by rw [abs_lt]; omega)
  omega

variable {G : Type}

theorem face_unroll [Group G] (v : Axis → ℤ) (p : Plane) (x : Link L → G) :
    (grid (side L)).face (wrapSite L v,p) x = (grid unit).face (v,p) (unroll L x) := by
  simp only [Sides.face,grid,← wrap_add]
  rfl

variable [TopologicalSpace G]

theorem unroll_cont : Continuous (unroll (G := G) L) :=
  continuous_pi fun e => continuous_apply (wrap L e)

def unrollMap : C(Link L → G,Cell → G) := ⟨unroll L,unroll_cont L⟩

end

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] (R : Colour G N) (ν : Measure G)
  [IsProbabilityMeasure ν]

section
variable {L : ℕ} [NeZero L] {β : ℝ} (hb : 0 ≤ β) (hs : β ≤ 1/1152)

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
/-- The plaquettes around a link of the torus have the same weight as on ℤ⁴. -/
theorem weight_unroll (hL : 2 ≤ L) (e : Cell) (x : Link L → G) :
    ((grid (side L)).wilson R (six _) hb hs).weight
      (((grid (side L)).wilson R (six _) hb hs).touch (wrap L e)) x =
        bond R β e (unroll L x) := by
  have t : ((grid (side L)).wilson R (six _) hb hs).touch (wrap L e) =
      around (side L) (wrap L e) := by
    ext p
    exact (mem_filter.trans (and_iff_right (mem_univ _))).trans (mem_around _ _ _).symm
  change exp (-(∑ p ∈ ((grid (side L)).wilson R (six _) hb hs).touch (wrap L e),
    β * (1 - R.trace ((grid (side L)).face p x)))) = _
  rw [t,← mul_sum,sum_around _ (side_ne hL),bond,sum_around _ unit_ne,neg_mul]
  refine congrArg (fun r => exp (-(β * r))) (sum_congr rfl fun q _ => ?_)
  change (1 - R.trace ((grid (side L)).face (wrapSite L e.1,q) x)) +
    (1 - R.trace ((grid (side L)).face (wrapSite L e.1 - side L (other e.2 q),q) x)) = _
  rw [← wrap_sub,face_unroll,face_unroll]

variable [ν.IsHaarMeasure]

include hb hs in
/-- The conditional averages of the torus law agree with those on ℤ⁴ for
observables which do not wrap around the torus. -/
theorem torus_heat (hL : 2 ≤ L) {B : Finset Cell} (inj : Set.InjOn (wrap L) (B : Set Cell))
    {e : Cell} (he : e ∈ B) (hi : nearby unit e ⊆ B) {f : C(Cell → G,ℝ)} (hf : Uses B f) :
    ∫ x, f (unroll L x) ∂law R ν L β = ∫ x, heat R β ν e f (unroll L x) ∂law R ν L β := by
  let S := grid (side L)
  let A : Action (Link L) G _ := S.wilson R (six _) hb hs
  let μ := Measure.pi fun _ : Link L => ν
  have : μ.IsMulRightInvariant := haar_right μ
  let F : C(Link L → G,ℝ) := f.comp (unrollMap L)
  let H : C(Link L → G,ℝ) := (heat R β ν e f).comp (unrollMap L)
  have k := A.conditional μ (wrap L e) 1 F (fun _ _ _ => rfl)
  have r : resample (A.step μ (wrap L e)) (wrap L e) F = H := by
    ext x
    have u (g : G) (j : Cell) (hj : j ∈ B) :
        unroll L (Function.update x (wrap L e) g) j = Function.update (unroll L x) e g j := by
      by_cases h : j = e
      · subst h
        simp [unroll]
      rw [Function.update_of_ne h,unroll,Function.update_of_ne (fun q => h (inj hj he q)),unroll]
    have a (g : G) : A.weight (A.touch (wrap L e)) (Function.update x (wrap L e) g) =
        bond R β e (Function.update (unroll L x) e g) :=
      (weight_unroll R hb hs hL e _).trans (bond_local R β e fun j hj => u g j (hi hj))
    have b (g : G) : F (Function.update x (wrap L e) g) = f (Function.update (unroll L x) e g) :=
      hf _ _ (u g)
    rw [resample_link ν (A.step μ (wrap L e)) rfl (wrap L e) (A.cont (A.touch (wrap L e)))
      (fun _ _ => rfl)]
    simp only [a,b]
    rfl
  rw [r] at k
  change ∫ x, F x ∂law R ν L β = ∫ x, H x ∂law R ν L β
  rw [integral_law R ν hb hs,integral_law R ν hb hs]
  unfold WilsonLocal.wilson Sides.moment
  congr 1
  simpa only [Action.pair,ContinuousMap.one_apply,mul_one,A,S.weight R (six _) hb hs] using k

end

/-! ## Comparison of two measures -/

variable (β : ℝ)

/-- The conditional averages are correct inside the box of radius m. -/
def Local (m : ℕ) (Q : Measure (Cell → G)) : Prop :=
  ∀ e, size e < m → ∀ f : C(Cell → G,ℝ), Uses (box m) f →
    ∫ x, f x ∂Q = ∫ x, heat R β ν e f x ∂Q

/-- The single-link conditional equations of the Wilson weight on ℤ⁴. -/
def Gibbs (Q : Measure (Cell → G)) : Prop :=
  ∀ e, ∀ f : C(Cell → G,ℝ), ∫ x, f x ∂Q = ∫ x, heat R β ν e f x ∂Q

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
theorem obs_integrable [Extra] (Q : Measure (Cell → G)) [IsProbabilityMeasure Q] (f : C(Cell → G,ℝ)) :
    Integrable f Q :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
theorem integral_close [Extra] (Q : Measure (Cell → G)) [IsProbabilityMeasure Q] {f g : C(Cell → G,ℝ)}
    {ε : ℝ} (h : ∀ x, |f x - g x| ≤ ε) : |∫ x, f x ∂Q - ∫ x, g x ∂Q| ≤ ε := by
  rw [← integral_sub (obs_integrable Q f) (obs_integrable Q g),← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ := Q) (f := fun x => f x - g x) (C := ε)
    (Eventually.of_forall h)

variable {β} (hb : 0 ≤ β) (hs : β ≤ 1/1152)

include hb hs in
theorem local_compare {k r : ℕ} {P Q : Measure (Cell → G)} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : Local R ν β (k+r) P) (hQ : Local R ν β (k+r) Q)
    {s : Finset Cell} (inside : ∀ e ∈ s, size e ≤ k) {f : C(Cell → G,ℝ)} (hf : Uses s f)
    {A : ℝ} (hA : ∀ x, |f x| ≤ A) :
    |∫ x, f x ∂P - ∫ x, f x ∂Q| ≤ 8 * A * s.card * (1/2 : ℝ)^r := by
  have h := local_decay R ν hb hs (q := 1/2) (by norm_num) (by norm_num)
    (by linarith only [hs]) (box_nonempty (k+r)) (fun e => k + r - size e)
    (fun p i hi j hj => by have := size_slow p hj hi; omega)
    (fun e _ he => nearby_box (by omega))
    (fun g => ∫ x, g x ∂P - ∫ x, g x ∂Q) (M := 2) (by norm_num)
    (fun c => by simp) (fun g h D q => by
      have a := abs_le.mp (integral_close P q)
      have b := abs_le.mp (integral_close Q q)
      rw [abs_le]
      constructor <;> linarith only [a.1,a.2,b.1,b.2])
    (fun e _ he g hg => by rw [← hP e (by omega) g hg,← hQ e (by omega) g hg])
    (fun e he => mem_box.mpr ((inside e he).trans (Nat.le_add_right k r))) hf hA (r := r)
    (fun e he => by have := inside e he; omega)
  exact h.trans_eq (by ring)

include hb hs in
/-- Two measures with correct conditional averages in a large box nearly agree. -/
theorem local_close (f : C(Cell → G,ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ P Q : Measure (Cell → G), IsProbabilityMeasure P → IsProbabilityMeasure Q →
      Local R ν β m P → Local R ν β m Q → |∫ x, f x ∂P - ∫ x, f x ∂Q| < ε := by
  obtain ⟨s,g,hg,h⟩ := uses_dense f (show 0 < ε/4 by positivity)
  let D := 8 * ‖g‖ * s.card
  have t : Tendsto (fun r : ℕ => D * (1/2 : ℝ)^r) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ))
      (by norm_num) (by norm_num)).const_mul D
  obtain ⟨r,hr⟩ := (t.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))).exists
  refine ⟨s.sup size + r,fun P Q _ _ hP hQ => ?_⟩
  have a := local_compare R ν hb hs hP hQ (fun e he => le_sup (f := size) he) hg
    (fun x => g.norm_coe_le_norm x)
  have b := abs_le.mp (integral_close P h)
  have c := abs_le.mp (integral_close Q h)
  have d := abs_le.mp (a.trans hr.le)
  rw [abs_lt]
  constructor <;> linarith only [b.1,b.2,c.1,c.2,d.1,d.2,hε]

variable (β) in
/-- The law on the torus of side n+1, read on ℤ^d. -/
def torus [Extra] (n : ℕ) : Measure (Cell → G) := (law R ν (n+1) β).map (unroll (n+1))

omit [T2Space G] [Nonempty N] in
theorem torus_prob [Extra] (n : ℕ) : IsProbabilityMeasure (torus R ν β n) := by
  have := probability R ν (n+1) β
  exact Measure.isProbabilityMeasure_map (unroll_cont (n+1)).measurable.aemeasurable

omit [CompactSpace G] [T2Space G] [Nonempty N] [IsTopologicalGroup G]
  [IsProbabilityMeasure ν] in
theorem torus_integral [Extra] (n : ℕ) (f : C(Cell → G,ℝ)) :
    ∫ x, f x ∂torus R ν β n = ∫ x, f (unroll (n+1) x) ∂law R ν (n+1) β :=
  integral_map (unroll_cont (n+1)).measurable.aemeasurable f.continuous.aestronglyMeasurable

variable [ν.IsHaarMeasure]

include hb hs in
theorem torus_local {m n : ℕ} (h : 2*m + 1 ≤ n) : Local R ν β m (torus R ν β n) := by
  intro e he f hf
  rw [torus_integral,torus_integral]
  exact torus_heat R ν hb hs (by omega) (wrap_inj (n+1) (m := m) (by omega))
    (mem_box.mpr he.le) (nearby_box he) hf

/-! ## The infinite-volume state -/

include hb hs in
/-- The periodic lattices have a common limit. -/
theorem exists_state : ∃ P : Measure (Cell → G), IsProbabilityMeasure P ∧
    ∀ f : C(Cell → G,ℝ), Tendsto (fun n : ℕ => ∫ x, f (unroll (n+1) x) ∂law R ν (n+1) β)
      atTop (𝓝 (∫ x, f x ∂P)) := by
  let q (n : ℕ) : ProbabilityMeasure (Cell → G) := ⟨torus R ν β n,torus_prob R ν n⟩
  obtain ⟨P,_,hP⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := q) (by simp)
  refine ⟨P,inferInstance,fun f => ?_⟩
  have c : CauchySeq fun n => ∫ x, f x ∂torus R ν β n := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨m,hm⟩ := local_close R ν hb hs f hε
    refine ⟨2*m+1,fun n hn => ?_⟩
    rw [Real.dist_eq]
    exact hm _ _ (torus_prob R ν _) (torus_prob R ν _) (torus_local R ν hb hs hn)
      (torus_local R ν hb hs le_rfl)
  have v : Continuous fun Q : ProbabilityMeasure (Cell → G) => ∫ x, f x ∂(Q : Measure (Cell → G)) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (BoundedContinuousFunction.mkOfCompact f)
  have t := le_nhds_of_cauchy_adhp c (hP.continuousAt_comp v.continuousAt)
  simpa only [torus_integral] using (show Tendsto _ atTop _ from t)

variable (β) in
open Classical in
/-- Infinite-volume Wilson measure for 0 ≤ β ≤ 1/1152, and zero elsewhere. -/
def state : Measure (Cell → G) :=
  if h : 0 ≤ β ∧ β ≤ 1/1152 then (exists_state R ν h.1 h.2).choose else 0

include hb hs in
theorem state_spec : IsProbabilityMeasure (state R ν β) ∧
    ∀ f : C(Cell → G,ℝ), Tendsto (fun n : ℕ => ∫ x, f (unroll (n+1) x) ∂law R ν (n+1) β)
      atTop (𝓝 (∫ x, f x ∂state R ν β)) := by
  rw [state,dif_pos ⟨hb,hs⟩]
  exact (exists_state R ν hb hs).choose_spec

include hb hs in
theorem state_prob : IsProbabilityMeasure (state R ν β) := (state_spec R ν hb hs).1

include hb hs in
theorem state_tendsto (f : C(Cell → G,ℝ)) :
    Tendsto (fun n : ℕ => ∫ x, f (unroll (n+1) x) ∂law R ν (n+1) β)
      atTop (𝓝 (∫ x, f x ∂state R ν β)) := (state_spec R ν hb hs).2 f

include hb hs in
/-- The limit satisfies the conditional equations at every link. -/
theorem state_gibbs : Gibbs R ν β (state R ν β) := by
  have p := state_prob R ν hb hs
  intro e
  have loc {s : Finset Cell} {g : C(Cell → G,ℝ)} (hg : Uses s g) :
      ∫ x, g x ∂state R ν β = ∫ x, heat R β ν e g x ∂state R ν β := by
    let m := max (size e + 1) (s.sup size)
    have sub : s ⊆ box m := fun i hi =>
      mem_box.mpr ((le_sup (f := size) hi).trans (le_max_right _ _))
    refine tendsto_nhds_unique_of_eventuallyEq (state_tendsto R ν hb hs g)
      (state_tendsto R ν hb hs (heat R β ν e g)) ?_
    filter_upwards [eventually_ge_atTop (2*m+1)] with n hn
    rw [← torus_integral,← torus_integral]
    exact torus_local R ν hb hs hn e (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
      g (hg.mono sub)
  intro f
  refine sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (abs_nonneg _)))
  obtain ⟨s,g,hg,h⟩ := uses_dense f (half_pos hε)
  have a := abs_le.mp (integral_close (state R ν β) h)
  have b := abs_le.mp (integral_close (state R ν β) (heat_close R β ν e h))
  rw [loc hg] at a
  rw [abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

include hb hs in
/-- Uniqueness: the conditional equations determine the measure. -/
theorem gibbs_unique {Q : Measure (Cell → G)} [IsProbabilityMeasure Q] (hQ : Gibbs R ν β Q) :
    Q = state R ν β := by
  have p := state_prob R ν hb hs
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  let g : C(Cell → G,ℝ) := f.toContinuousMap
  refine sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (abs_nonneg _)))
  obtain ⟨m,hm⟩ := local_close R ν hb hs g hε
  have h := hm Q (state R ν β) inferInstance p (fun e _ f _ => hQ e f)
    (fun e _ f _ => state_gibbs R ν hb hs e f)
  rw [zero_add]
  exact h.le

/-! ## Translation invariance -/

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Group G] in
theorem shift_cont [Extra] (a : Axis → ℤ) : Continuous (shift (G := G) a) :=
  continuous_pi fun e => continuous_apply (e.1 + a,e.2)

def shiftMap [Extra] (a : Axis → ℤ) : C(Cell → G,Cell → G) := ⟨shift a,shift_cont a⟩

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem bond_shift (a : Axis → ℤ) (e : Cell) (x : Cell → G) :
    bond R β e (shift a x) = bond R β (e.1 + a,e.2) x := by
  have f (v : Axis → ℤ) (p : Plane) :
      (grid unit).face (v,p) (shift a x) = (grid unit).face (v+a,p) x := by
    simp only [Sides.face,grid,shift,add_right_comm]
  unfold bond
  rw [sum_around _ unit_ne,sum_around _ unit_ne]
  simp only [f,sub_add_eq_add_sub]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [Group G] in
theorem update_shift (a : Axis → ℤ) (e : Cell) (x : Cell → G) (g : G) :
    Function.update (shift a x) e g = shift a (Function.update x (e.1 + a,e.2) g) := by
  funext j
  by_cases h : j = e
  · subst h
    simp [shift]
  have n : (j.1 + a,j.2) ≠ (e.1 + a,e.2) := fun q => by
    obtain ⟨u,v⟩ := Prod.mk.inj q
    exact h (Prod.ext (add_right_cancel u) v)
  rw [Function.update_of_ne h,shift,shift,Function.update_of_ne n]

omit [Nonempty N] [ν.IsHaarMeasure] in
theorem heat_shift (a : Axis → ℤ) (e : Cell) (f : C(Cell → G,ℝ)) (x : Cell → G) :
    heat R β ν e f (shift a x) = heat R β ν (e.1 + a,e.2) (f.comp (shiftMap a)) x := by
  simp only [heat_apply,update_shift,bond_shift]
  rfl

include hb hs in
theorem shift_state (a : Axis → ℤ) (f : C(Cell → G,ℝ)) :
    ∫ x, f (shift a x) ∂state R ν β = ∫ x, f x ∂state R ν β := by
  have p := state_prob R ν hb hs
  have m : AEMeasurable (shift (G := G) a) (state R ν β) := (shift_cont a).measurable.aemeasurable
  have := Measure.isProbabilityMeasure_map m
  have i (g : C(Cell → G,ℝ)) : ∫ x, g x ∂(state R ν β).map (shift a) =
      ∫ x, g (shift a x) ∂state R ν β := integral_map m g.continuous.aestronglyMeasurable
  have q : Gibbs R ν β ((state R ν β).map (shift a)) := by
    intro e g
    rw [i,i]
    simp only [heat_shift]
    exact state_gibbs R ν hb hs (e.1 + a,e.2) (g.comp (shiftMap a))
  rw [← i,gibbs_unique R ν hb hs q]

/-! ## Exponential clustering -/

theorem rate_sub {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (n c : ℕ) :
    q^(n-c) ≤ (q⁻¹)^c * q^n := by
  rcases le_total c n with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left,pow_add,← mul_assoc,← mul_pow,inv_mul_cancel₀ hq.ne',one_pow,
      one_mul]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.sub_eq_zero_of_le h,pow_zero,pow_add,mul_right_comm,← mul_pow,inv_mul_cancel₀ hq.ne',
    one_pow,one_mul]
  exact one_le_pow₀ ((one_le_inv₀ hq).mpr hq1)

include hb hs in
/-- Two local observables separated by n time steps are correlated at most by a constant
times qⁿ, for every rate q between 576 β and 1. -/
theorem cluster_rate {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hr : 576*β ≤ q) {s t : Finset Cell}
    {F f : C(Cell → G,ℝ)} (hF : Uses s F) (hf : Uses t f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |∫ x, F x * f (shift (Pi.single 0 (n:ℤ)) x) ∂state R ν β -
        (∫ x, F x ∂state R ν β) * ∫ x, f x ∂state R ν β| ≤ C * q^n := by
  have p := state_prob R ν hb hs
  let P := state R ν β
  let a := s.sup size
  let b := t.sup size
  have bF (x) : |F x| ≤ ‖F‖ := F.norm_coe_le_norm x
  have mF : |∫ x, F x ∂P| ≤ ‖F‖ := by
    simpa using integral_close P (f := F) (g := 0) (fun x => by simpa using bF x)
  refine ⟨8 * ‖F‖ * ‖f‖ * t.card * (q⁻¹)^(a+b),by positivity,fun n => ?_⟩
  let v : Axis → ℤ := Pi.single 0 (n:ℤ)
  let t' : Finset Cell := t.image fun e => (e.1 + v,e.2)
  let m := b + 2*n + 1
  let L (g : C(Cell → G,ℝ)) := ∫ x, (F*g) x ∂P - (∫ x, F x ∂P) * ∫ x, g x ∂P
  have v₀ : v 0 = n := by simp [v]
  have vc (c : Axis) : (v c).natAbs ≤ n := by
    by_cases h : c = 0
    · rw [h,v₀,Int.natAbs_natCast]
    simp [v,h]
  have place (e : Cell) (he : e ∈ t') : size e ≤ b + n ∧ n ≤ (e.1 0).natAbs + b := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    have l : size i ≤ b := le_sup (f := size) hi
    constructor
    · refine Finset.sup_le fun c _ => ?_
      have x := coord_le i c
      have y := vc c
      change (i.1 c + v c).natAbs ≤ b + n
      omega
    have x := coord_le i 0
    change n ≤ (i.1 0 + v 0).natAbs + b
    omega
  have h := local_decay R ν hb hs hq hq1 hr (box_nonempty m)
    (fun e => min (m - size e) ((e.1 0).natAbs - a))
    (fun p i hi j hj => by
      have x := size_slow p hj hi
      have y := links_close p hi hj 0
      omega)
    (fun e _ he => nearby_box (by omega)) L (M := 2*‖F‖) (by positivity)
    (fun c => by simp [L,integral_mul_const]) (fun g h D q => by
      have x : |∫ x, (F*g) x ∂P - ∫ x, (F*h) x ∂P| ≤ ‖F‖ * D := by
        refine integral_close P fun x => ?_
        rw [ContinuousMap.mul_apply,ContinuousMap.mul_apply,← mul_sub,abs_mul]
        exact mul_le_mul (bF x) (q x) (abs_nonneg _) (norm_nonneg _)
      have y : |(∫ x, F x ∂P) * ∫ x, g x ∂P - (∫ x, F x ∂P) * ∫ x, h x ∂P| ≤ ‖F‖ * D := by
        rw [← mul_sub,abs_mul]
        exact mul_le_mul mF (integral_close P q) (abs_nonneg _) (norm_nonneg _)
      have x := abs_le.mp x
      have y := abs_le.mp y
      rw [abs_le]
      constructor <;> linarith only [x.1,x.2,y.1,y.2])
    (fun e _ he g _ => by
      have far : a < (e.1 0).natAbs := by omega
      have out : e ∉ s := fun i => by
        have x : size e ≤ a := le_sup (f := size) i
        have y := coord_le e 0
        omega
      have o (x : Cell → G) (z : G) : F (Function.update x e z) = F x :=
        hF _ _ fun j hj => Function.update_of_ne (by rintro rfl; exact out hj) _ _
      have x := state_gibbs R ν hb hs e (F*g)
      rw [heat_mul R β ν e F g o] at x
      change _ - _ * _ = _ - _ * _
      rw [x,state_gibbs R ν hb hs e g])
    (s := t') (fun e he => mem_box.mpr (by have := (place e he).1; omega))
    (f := f.comp (shiftMap v)) (fun x y q => hf _ _ fun e he => q _ (mem_image_of_mem _ he))
    (A := ‖f‖) (fun x => f.norm_coe_le_norm _) (r := n - (a+b))
    (fun e he => by have := place e he; omega)
  have e : L (f.comp (shiftMap v)) = ∫ x, F x * f (shift v x) ∂P -
      (∫ x, F x ∂P) * ∫ x, f x ∂P := by
    rw [← shift_state R ν hb hs v f]
    rfl
  rw [e] at h
  have c : (t'.card : ℝ) ≤ t.card := by exact_mod_cast card_image_le
  refine h.trans ?_
  calc 4 * (2*‖F‖) * ‖f‖ * t'.card * q^(n-(a+b))
      ≤ 4 * (2*‖F‖) * ‖f‖ * t.card * ((q⁻¹)^(a+b) * q^n) :=
        mul_le_mul (mul_le_mul_of_nonneg_left c (by positivity)) (rate_sub hq hq1 n (a+b))
          (by positivity) (by positivity)
    _ = _ := by ring

include hb hs in
/-- Two local observables separated by n time steps are correlated at most
by a constant times 2^(-n). -/
theorem cluster {s t : Finset Cell} {F f : C(Cell → G,ℝ)} (hF : Uses s F) (hf : Uses t f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |∫ x, F x * f (shift (Pi.single 0 (n:ℤ)) x) ∂state R ν β -
        (∫ x, F x ∂state R ν β) * ∫ x, f x ∂state R ν β| ≤ C * (1/2 : ℝ)^n :=
  cluster_rate R ν hb hs (by norm_num) (by norm_num) (by linarith only [hs]) hF hf

end

end
end Theory.WilsonInfinite
