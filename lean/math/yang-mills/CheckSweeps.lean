import CheckDrops

/-!
# Finite tests with time separation growing with the box

The squared increment is exactly a variance on two spatial planes.
For integer displacements the discretization is compatible with
translation even before taking limits. The resulting inequalities
are valid simultaneously on expanding segments of physical time.

For a given positive integer step, failure of the gap at the target
rate forces exponential growth of a rescaled variance throughout
the late part of each sufficiently large segment. The same growth
is then necessary for a polynomial in the conditional averages of
even and odd layers. A strict ratio below one for the original
variance on sufficiently many pairs would give a positive gap.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open YangMills
variable {g : GaugeGroup} {C : WilsonFamily g}

namespace Reflected
open Wilson Wilson.ObservablePhases Mirror
open scoped Classical

variable {T : Hierarchy C} {B : Maxwell.Reference g} {D : WilsonData B C}
  {p : ℕ → ℕ} {V : PeriodPointTable C} {n : ℕ}

open WilsonHankel

open WilsonDyadic

open WilsonResampling
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

/-- Wave parameter in lattice units for an integer physical step. -/
def coupling (C : WilsonFamily g) (k N : ℕ) : ℝ :=
  Real.log 4 / ((k:ℝ) * (C.denominator N).val)

theorem scaled_step (C : WilsonFamily g) (k N i : ℕ) (hk : 0 < k) :
    (((k*i)*(C.denominator N).val : ℕ):ℝ) * coupling C k N = i * Real.log 4 := by
  have hd : 0 < (C.denominator N).val := (C.denominator N).pos
  unfold coupling
  push_cast
  field_simp

def sweepAt (D : WilsonData B C) (p : ℕ → ℕ) (k i : ℕ) (w : Raw C) (b : ℕ × ℕ) : ℝ := by
  let N := b.2
  let m := p b.1
  let u := shift ((k:ℝ)*i+k) w
  let v := shift ((k:ℝ)*i) w
  let R := observable D (symmetric C) N m
  have := C.probability
  exact costAt C.haar (C.beta N m) (half C N m) (k*i*(C.denominator N).val)
    (coupling C k N) (R u - R v)

theorem away (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (k i : ℕ) {w : Raw C} (hw : w ∈ Future C) {t : ℝ} (ht : (k:ℝ)*i ≤ t) :
    ∀ᶠ b in latticeLimit, StripOnly C (symmetric C) (k*i) b.2 (p b.1) (shift t w) := by
  apply strip_eventually D c (symmetric_approx C) hp
  intro x hx
  rw [shifted_points] at hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  rw [Nat.cast_mul,shift_time]
  linarith [hw.2 y hy]

theorem strip_bulk {l : ℕ+} {K n : ℕ} (h : l.val = 2*K) :
    strip l K n ⊆ bulk (layers l K) n :=
  fun e i => in_bulk h e i.1 i.2

theorem sweep_fixed (D : WilsonData B C) (c : WilsonTrajectory B C) (p : ℕ → ℕ)
    (k i : ℕ) (hk : 0 < k) {w : Raw C} (b : ℕ × ℕ)
    (hu : StripOnly C (symmetric C) (k*i) b.2 (p b.1) (shift ((k:ℝ)*i+k) w))
    (hv : StripOnly C (symmetric C) (k*i) b.2 (p b.1) (shift ((k:ℝ)*i) w)) :
    varianceAt D p (shift ((k:ℝ)*i+k) w) (shift ((k:ℝ)*i) w) b ≤
      (4 * sweepAt D p k i w b) * (1/16:ℝ)^i := by
  let N := b.2
  let m := p b.1
  let u := shift ((k:ℝ)*i+k) w
  let v := shift ((k:ℝ)*i) w
  let R := observable D (symmetric C) N m
  let l := C.period m * C.denominator N
  let n := k*i*(C.denominator N).val
  let K := half C N m
  have := C.probability
  have := C.invariantHaar
  have t := even_period c N m
  have a : ∀ U V, EqOn U V (strip l K n) → (R u - R v) U = (R u - R v) V :=
    fun U V h => congrArg₂ (· - ·) (hu U V h) (hv U V h)
  let q := covariance (productLaw l C.haar) (density (action g l (C.beta N m))) (density_pos _)
  have j : 0 ≤ varianceAt D p u v b := add_nonneg (q.nonneg _) (q.nonneg _)
  exact physical_scale j (scaled_step C k N i hk)
    (compare_wall C.haar (C.beta N m) t n (coupling C k N) (R u - R v)
      (fun U V e => a U V (e.mono strip_front)) (fun U V e => a U V (e.mono (strip_bulk t))))

theorem sweep_bound (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (k i : ℕ) (hk : 0 < k) {w : Raw C} (hw : w ∈ Future C) :
    ∀ᶠ b in latticeLimit, varianceAt D p (shift ((k:ℝ)*i+k) w) (shift ((k:ℝ)*i) w) b ≤
      (4 * sweepAt D p k i w b) * (1/16:ℝ)^i := by
  filter_upwards [away D c hp k i hw (le_add_of_nonneg_right (Nat.cast_nonneg k)),
    away D c hp k i hw le_rfl] with b hu hv
  exact sweep_fixed D c p k i hk b hu hv

/-- A single family of finite variance bounds. Each word has a
separate constant and sequence of successful measurements. -/
def UniformSweep (D : WilsonData B C) (p : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ w ∈ Future C, ∃ A : ℝ, ∃ᶠ i : ℕ in atTop, ∃ᶠ b in latticeLimit, sweepAt D p k i w b ≤ A

theorem wall_of_sweep (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (k : ℕ) (hk : 0 < k) (u : UniformSweep D p k) : WallBound D p k := by
  intro w hw
  obtain ⟨A,b⟩ := u w hw
  refine ⟨4*A,b.mono ?_⟩
  intro i e
  refine (e.and_eventually (sweep_bound D c hp k i hk hw)).mono ?_
  intro a ha
  exact ha.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha.1
    (by norm_num)) (by positivity))

theorem gap_from_sweeps (c : WilsonTrajectory B C) (r : FixedPointReturns C V)
    (hp : StrictMono p) (h : ContinuumLimit D V p T) {k : ℕ} (hk : 0 < k)
    (d : UniformSweep D p k) :
    Disjoint (operatorEnergies T) (Ioo 0 (rate k)) :=
  gap_from_walls c r hp h (by exact_mod_cast hk : (0:ℝ) < k) (wall_of_sweep D c hp k hk d)

/-- The exact integer-time displacement at this particular resolution. -/
def delta (C : WilsonFamily g) (N m k : ℕ) : Site (C.period m * C.denominator N) :=
  fun i => if i = timeAxis then ((C.denominator N).val*k : ℕ) else 0

theorem step_node (C : WilsonFamily g) (N m k : ℕ) (x : Spacetime)
    (h : 0 ≤ time x) :
    node C (symmetric C) N m (x + WilsonTime.along k) =
      node C (symmetric C) N m x + delta C N m k := by
  funext i
  by_cases e : i = timeAxis
  · subst i
    have a : (x + WilsonTime.along k) timeAxis = x timeAxis + k := shift_time _ _
    change 0 ≤ x timeAxis at h
    have b : 0 ≤ x timeAxis + k := by positivity
    simp only [node,symmetric,delta,Pi.add_apply,ite_true,a,not_lt.mpr h,
      not_lt.mpr b,ite_false,mul_add]
    rw [← Nat.cast_mul,round_add_natCast,Int.cast_add,Int.cast_natCast]
  · have a : (x + WilsonTime.along k) i = x i := by
      simp [WilsonTime.along,show i ≠ 3 from e]
    simp only [node,symmetric,delta,Pi.add_apply,ite_eq_right e,a,add_zero]

theorem step_value (D : WilsonData B C) (N m k : ℕ) {w : Raw C} (a : w ∈ Future C)
    (U : Configuration g (C.period m * C.denominator N)) :
    value C (symmetric C) N m (shift k w) U =
      value C (symmetric C) N m w (shifted g (delta C N m k) U) := by
  simp only [value,shift,move,List.map_map,Function.comp_def]
  apply congrArg List.prod
  apply List.map_congr_left
  intro z hz
  rw [step_node C N m k _ (a.2 _ (List.mem_map_of_mem hz)).le,D.translate]
  rfl

theorem step_mean (D : WilsonData B C) (p : ℕ → ℕ) (b : ℕ × ℕ) (k : ℕ)
    {w : Raw C} (a : w ∈ Future C) :
    integralAt C (symmetric C) p (shift k w) b = integralAt C (symmetric C) p w b := by
  obtain ⟨j,N⟩ := b
  have := C.probability
  have := C.invariantHaar
  have l := shift_law C.haar (delta C N (p j) k) (C.beta N (p j))
  have e := integral_map (μ := wilsonLaw g (C.period (p j) * C.denominator N) (C.beta N (p j)) C.haar)
    l.measurable.aemeasurable
    (observable D (symmetric C) N (p j) w).continuous.aestronglyMeasurable
  rw [l.map_eq] at e
  simp only [integralAt,step_value D _ _ k a]
  exact e.symm

theorem slide_reverse (C : WilsonFamily g) (N m k : ℕ)
    (U : Configuration g (C.period m * C.denominator N)) :
    shifted g (delta C N m k)
      (timeMirrorLinks (shifted g (delta C N m k) U)) = timeMirrorLinks U := by
  let d := delta C N m k
  have e (x : Site (C.period m * C.denominator N)) :
      timeMirror (x+d) = timeMirror x - d := by
    funext i
    by_cases hi : i = timeAxis
    · subst i
      simp only [timeMirror,Pi.add_apply,Pi.sub_apply,ite_true,sub_eq_add_neg,neg_add_rev,add_comm]
    · simp only [timeMirror,hi,d,delta,Pi.add_apply,Pi.sub_apply,ite_false,add_zero,sub_zero]
  have j (x : Site (C.period m * C.denominator N)) (i : Axis) :
      timeMirror (x+d) - Pi.single i 1 + d = timeMirror x - Pi.single i 1 := by
    rw [e]; abel
  funext t
  change timeMirrorLinks (shifted g d U) (t.1+d,t.2) = _
  simp only [timeMirrorLinks,shifted,ContinuousMap.coe_mk,slide,Equiv.coe_fn_mk,j,
    show ∀ x, timeMirror (x+d) + d = timeMirror x from fun x => by rw [e,sub_add_cancel]]

/-- The finite reflection kernel is Hankel on every integer-time
orbit, without taking a limit in either cutoff. -/
theorem slide_kernel (D : WilsonData B C) (p : ℕ → ℕ) (b : ℕ × ℕ) (k : ℕ)
    {u w : Raw C} (hu : u ∈ Future C) (hw : w ∈ Future C) :
    kernelAt D p b (shift k u) w = kernelAt D p b u (shift k w) := by
  let N := b.2
  let m := p b.1
  let l := C.period m * C.denominator N
  let R := observable D (symmetric C) N m
  let f := fun U => star (R (shift k u) (timeMirrorLinks U)) * R w U
  have hf : Continuous f :=
    (((R _).continuous.comp (reversal g l).continuous).star).mul (R w).continuous
  have := C.probability
  have := C.invariantHaar
  have v := shift_law C.haar (delta C N m k) (C.beta N m)
  have s := integral_map (μ := wilsonLaw g l (C.beta N m) C.haar)
    v.measurable.aemeasurable hf.aestronglyMeasurable
  rw [v.map_eq] at s
  have a (U : Configuration g l) :
      f (shifted g (delta C N m k) U) = star (R u (timeMirrorLinks U)) * R (shift k w) U := by
    simp only [f,R,observable,ContinuousMap.coe_mk,step_value D N m k hu,step_value D N m k hw,
      slide_reverse]
  simp only [a] at s
  exact congrArg Complex.re s

def orbit (w : Raw C) (k i : ℕ) := shift ((k:ℝ)*i) w

theorem orbit_good {w : Raw C} (hw : w ∈ Future C) (k i : ℕ) :
    orbit w k i ∈ Future C :=
  shift_future hw (by positivity)

theorem orbit_next (w : Raw C) (k i : ℕ) :
    orbit w k (i+1) = shift k (orbit w k i) := by
  rw [orbit,orbit,shift_shift,Nat.cast_succ,mul_add,mul_one]

def measured (D : WilsonData B C) (p : ℕ → ℕ) (k : ℕ) (w : Raw C)
    (b : ℕ × ℕ) (i : ℕ) :=
  varianceAt D p (orbit w k (i+1)) (orbit w k i) b

theorem orbit_pair (D : WilsonData B C) (c : WilsonTrajectory B C) (p : ℕ → ℕ)
    (k : ℕ) {w : Raw C} (hw : w ∈ Future C) (b : ℕ × ℕ) (i : ℕ)
    (u : FrontOnly C (symmetric C) b.2 (p b.1) (orbit w k i))
    (v : FrontOnly C (symmetric C) b.2 (p b.1) (orbit w k (i+1))) :
    diffPair (kernelAt D p b) (orbit w k) i i = measured D p k w b i := by
  have e := variance_identity D c p b v u
  have r : integralAt C (symmetric C) p (orbit w k (i+1)) b =
      integralAt C (symmetric C) p (orbit w k i) b := by
    rw [orbit_next]
    exact step_mean D p b k (orbit_good hw k i)
  rw [r,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at e
  exact e

theorem finite_segment (D : WilsonData B C) (c : WilsonTrajectory B C)
    (p : ℕ → ℕ) (k : ℕ) {w : Raw C} (hw : w ∈ Future C)
    (b : ℕ × ℕ) (m : ℕ)
    (d : ∀ i, i ≤ m+1 → FrontOnly C (symmetric C) b.2 (p b.1) (orbit w k i)) :
    Segment (measured D p k w b) m := by
  have tr (i j : ℕ) : kernelAt D p b (orbit w k (i+1)) (orbit w k j) =
      kernelAt D p b (orbit w k i) (orbit w k (j+1)) := by
    rw [orbit_next,orbit_next w k j]
    exact slide_kernel D p b k (orbit_good hw k i) (orbit_good hw k j)
  have s := diffPair.segment (m := m) tr (fun i hi a =>
    kernelAt_test D c p b a (d _ (show i+3 ≤ m+1 by omega)) (d _ (show i+2 ≤ m+1 by omega))
      (d _ (show i+1 ≤ m+1 by omega)) (d i (by omega)))
  intro i hi a
  have r (j : ℕ) (hj : j ≤ m) := orbit_pair D c p k hw b j (d j (by omega))
    (d (j+1) (by omega))
  rw [← r _ hi,← r (i+1) (by omega),← r i (by omega)]
  exact s i hi a

/-- Number of full steps fitting inside one eighth of the torus. -/
def horizon (C : WilsonFamily g) (k m : ℕ) := (C.period m).val / (k*8)

theorem horizon_large (C : WilsonFamily g) (hp : StrictMono p) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun b : ℕ × ℕ => horizon C k (p b.1)) latticeLimit atTop := by
  apply tendsto_atTop.mpr
  intro n
  apply eventually_curry_iff.mpr
  filter_upwards [(C.periodStrict.tendsto_atTop.comp hp.tendsto_atTop).eventually
    (eventually_ge_atTop (n * (k*8)))] with j h
  exact Eventually.of_forall fun _ => (Nat.le_div_iff_mul_le (by positivity : 0 < k*8)).mpr h

theorem horizon_strip (D : WilsonData B C) (c : WilsonTrajectory B C) {w : Raw C}
    (hw : w ∈ Future C) (m k : ℕ)
    (q : ∀ z ∈ w.toFinset, time z.1 + k < (C.period m).val / (4:ℝ))
    {i : ℕ} (hi : i ≤ horizon C k m) {t : ℝ} (a : (k:ℝ)*i ≤ t) (d : t ≤ (k:ℝ)*i+k) :
    ∀ᶠ N in atTop, StripOnly C (symmetric C) (k*i) N m (shift t w) := by
  have y : (i:ℝ)*(k*8) ≤ (C.period m).val := by
    exact_mod_cast (Nat.mul_le_mul_right (k*8) hi).trans (Nat.div_mul_le_self _ _)
  apply strip_fixed D c (symmetric_approx C)
  · intro x hx
    rw [shifted_points] at hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    rw [Nat.cast_mul,shift_time]
    linarith [hw.2 z hz]
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    rw [Nat.cast_mul,shift_time]
    linarith [q v (List.mem_toFinset.mpr hv)]

def Visible (C : WilsonFamily g) (w : Raw C) (k m N : ℕ) :=
  ∀ i, i ≤ horizon C k m →
    StripOnly C (symmetric C) (k*i) N m (shift ((k:ℝ)*i+k) w) ∧
    StripOnly C (symmetric C) (k*i) N m (shift ((k:ℝ)*i) w)

theorem visible_eventually (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (k : ℕ) {w : Raw C} (hw : w ∈ Future C) :
    ∀ᶠ b in latticeLimit, Visible C w k (p b.1) b.2 := by
  apply eventually_curry_iff.mpr
  have r : Tendsto (fun j => ((C.period (p j)).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (C.periodStrict.tendsto_atTop.comp hp.tendsto_atTop)
  have e : ∀ᶠ j in atTop, ∀ z ∈ w.toFinset, time z.1 + k < (C.period (p j)).val / (4:ℝ) := by
    apply (eventually_all_finset w.toFinset).mpr
    intro z _
    filter_upwards [r.eventually (eventually_gt_atTop (4*(time z.1 + k)))] with j hj
    linarith
  filter_upwards [e] with j hj
  let m := p j
  unfold Visible
  simp_rw [← Finset.mem_range_succ_iff]
  apply (eventually_all_finset _).mpr
  intro i hi
  have y {t : ℝ} := horizon_strip D c hw m k hj (Finset.mem_range_succ_iff.mp hi) (t := t)
  exact (y (le_add_of_nonneg_right (Nat.cast_nonneg k)) le_rfl).and
    (y le_rfl (le_add_of_nonneg_right (Nat.cast_nonneg k)))

/-- The translated increments use the same nodes, with an integer
spatial-grid displacement in the time coordinate. -/
theorem orbit_unfold (w : Raw C) (k i : ℕ) :
    orbit w k (i+1) = shift ((k:ℝ)*i+k) w := by
  rw [orbit,Nat.cast_succ,mul_add,mul_one]

theorem front_visible {w : Raw C} {k m N : ℕ} (e : Visible C w k m N)
    (i : ℕ) (hi : i ≤ horizon C k m + 1) :
    FrontOnly C (symmetric C) N m (orbit w k i) := by
  cases i with
  | zero =>
    exact fun U V t => (e 0 (Nat.zero_le _)).2 U V (t.mono strip_front)
  | succ i =>
    rw [orbit_unfold]
    exact fun U V t => (e i (by omega)).1 U V (t.mono strip_front)

def weighted (D : WilsonData B C) (p : ℕ → ℕ) (k : ℕ) (w : Raw C)
    (b : ℕ × ℕ) (i : ℕ) := (16:ℝ)^i * measured D p k w b i

theorem visible_cost (D : WilsonData B C) (c : WilsonTrajectory B C) (p : ℕ → ℕ)
    {k : ℕ} (hk : 0 < k) {w : Raw C} {b : ℕ × ℕ} (e : Visible C w k (p b.1) b.2)
    (i : ℕ) (hi : i ≤ horizon C k (p b.1)) :
    weighted D p k w b i ≤ 4*sweepAt D p k i w b := by
  have j := sweep_fixed D c p k i hk b (e i hi).1 (e i hi).2
  rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm] at j
  rw [weighted,measured,orbit_unfold]
  exact j

theorem weighted_limit (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (s : Samples T p) (k : ℕ) {w : Raw C} (hw : w ∈ Future C) (i : ℕ) :
    Tendsto (fun b => weighted D p k w b i) latticeLimit
      (𝓝 ((16:ℝ)^i * stride (kernel D T) (fun t => shift t w) ((k:ℝ)*i) k)) := by
  simp only [weighted,measured,orbit_unfold]
  exact tendsto_const_nhds.mul (variance_limit D c hp s hw (Nat.cast_nonneg k) (by positivity))

def GrowthInBoxes (C : WilsonFamily g) (p : ℕ → ℕ) (k : ℕ)
    (f : ℕ × ℕ → ℕ → ℝ) : Prop :=
  ∃ (q A : ℝ) (n : ℕ), 1 < q ∧ 0 < A ∧
    ∀ᶠ b in latticeLimit, ∀ i, n ≤ i → i ≤ horizon C k (p b.1) → A*q^i ≤ f b i

theorem box_alternative (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (s : Samples T p) (k : ℕ) {w : Raw C} (hw : w ∈ Future C) :
    sparse (kernel D T) (fun t => shift t w) k ∨ GrowthInBoxes C p k (weighted D p k w) := by
  let F := fun i : ℕ => (16:ℝ)^i * stride (kernel D T) (fun t => shift t w) ((k:ℝ)*i) k
  have a (i : ℕ) : 0 ≤ F i := mul_nonneg (by positivity)
    ((path D s hw).stride_positive (reflection_form D c hp s) (by positivity) (Nat.cast_nonneg k))
  have u : ∀ᶠ b in latticeLimit,
      Segment (weighted D p k w b) (horizon C k (p b.1)) := by
    filter_upwards [visible_eventually D c hp k hw] with b t
    exact (finite_segment D c p k hw b _ (front_visible t)).scale
  rcases matrix_dichotomy a (weighted_limit D c hp s k hw) u with b|b
  · refine Or.inl ⟨F 0,Eventually.frequently (Eventually.of_forall ?_)⟩
    intro i
    rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    exact b (Nat.zero_le i)
  · exact Or.inr b

theorem cost_in_boxes (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    {k : ℕ} (hk : 0 < k) {w : Raw C} (hw : w ∈ Future C)
    (g : GrowthInBoxes C p k (weighted D p k w)) :
    GrowthInBoxes C p k (fun b i => sweepAt D p k i w b) := by
  obtain ⟨q,A,n,u,v,t⟩ := g
  refine ⟨q,A/4,n,u,by positivity,?_⟩
  filter_upwards [t,visible_eventually D c hp k hw] with b e f
  intro i hi h
  linarith only [e i hi h, visible_cost D c p hk f i h]

theorem box_obstruction (c : WilsonTrajectory B C) (r : FixedPointReturns C V)
    (hp : StrictMono p) (h : ContinuumLimit D V p T) {k : ℕ} (hk : 0 < k)
    (fail : ¬ Disjoint (operatorEnergies T) (Ioo 0 (rate k))) :
    ∃ w ∈ Future C, GrowthInBoxes C p k (weighted D p k w) ∧
      GrowthInBoxes C p k (fun b i => sweepAt D p k i w b) := by
  obtain ⟨P⟩ := h.vacuumSectors
  have s := samples r hp h
  have b := reflection_form D c hp s
  have t : 0 < (k:ℝ) := by exact_mod_cast hk
  by_contra! e
  have y : SparseBound D T k := by
    intro w hw
    refine (box_alternative D c hp s k hw).resolve_right ?_
    intro j
    exact e w hw j (cost_in_boxes D c hp hk hw j)
  exact fail (gap_of_phase_square h.reconstruction P t
    (phase_from_grid h.reconstruction s h.phaseCorrelations b t (sparse_grid s b t y)))

/-- A single successful index, arbitrarily far out in arbitrarily
large boxes, suffices. No fixed separation or choice of subsequence
needs to work for different words. -/
def Thin (C : WilsonFamily g) (p : ℕ → ℕ) (k : ℕ) (f : ℕ × ℕ → ℕ → ℝ) : Prop :=
  ∀ q : ℝ, 1 < q → ∀ n : ℕ, ∃ᶠ b in latticeLimit,
    ∃ i, n ≤ i ∧ i ≤ horizon C k (p b.1) ∧ f b i ≤ q^i

theorem Thin.excludes {k : ℕ} {f : ℕ × ℕ → ℕ → ℝ} (u : Thin C p k f) :
    ¬ GrowthInBoxes C p k f := by
  rintro ⟨q,A,n,hq,hA,s⟩
  obtain ⟨r,hr,hrq⟩ := exists_between hq
  have q0 : 0 < q := zero_lt_one.trans hq
  have ar : 0 ≤ r/q := div_nonneg (zero_lt_one.trans hr).le q0.le
  have l := tendsto_pow_atTop_nhds_zero_of_lt_one ar ((div_lt_one q0).mpr hrq)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (l.eventually (gt_mem_nhds hA))
  obtain ⟨b,⟨i,hi,hj,e⟩,h⟩ := ((u r hr (max n m)).and_eventually s).exists
  have a := hm i (le_trans (le_max_right _ _) hi)
  rw [div_pow,div_lt_iff₀ (by positivity)] at a
  exact a.not_ge ((h i (le_trans (le_max_left _ _) hi) hj).trans e)

theorem Thin.at_horizon {k : ℕ} (hp : StrictMono p) (hk : 0 < k)
    {f : ℕ × ℕ → ℕ → ℝ}
    (e : ∀ q : ℝ, 1 < q → ∃ᶠ b in latticeLimit,
      f b (horizon C k (p b.1)) ≤ q ^ horizon C k (p b.1)) :
    Thin C p k f := by
  intro q hq n
  have t := (horizon_large C hp hk).eventually (eventually_ge_atTop n)
  exact ((e q hq).and_eventually t).mono fun b a => ⟨_,a.2,le_rfl,a.1⟩

theorem gap_from_boxes (c : WilsonTrajectory B C) (r : FixedPointReturns C V)
    (hp : StrictMono p) (h : ContinuumLimit D V p T) {k : ℕ} (hk : 0 < k)
    (e : ∀ w ∈ Future C, Thin C p k (fun b i => sweepAt D p k i w b)) :
    Disjoint (operatorEnergies T) (Ioo 0 (rate k)) := by
  by_contra f
  obtain ⟨w,hw,_,u⟩ := box_obstruction c r hp h hk f
  exact (e w hw).excludes u

theorem gap_from_measured (c : WilsonTrajectory B C) (r : FixedPointReturns C V)
    (hp : StrictMono p) (h : ContinuumLimit D V p T) {k : ℕ} (hk : 0 < k)
    (e : ∀ w ∈ Future C, Thin C p k (weighted D p k w)) :
    Disjoint (operatorEnergies T) (Ioo 0 (rate k)) := by
  by_contra f
  obtain ⟨w,hw,u,_⟩ := box_obstruction c r hp h hk f
  exact (e w hw).excludes u

/-- One strict factor below one, common to every word. No uniform
prefactor or convergence rate is required. -/
def Ratio (D : WilsonData B C) (p : ℕ → ℕ) (k : ℕ) (r : ℝ) :=
  ∀ w ∈ Future C, ∀ n : ℕ, ∃ᶠ b in latticeLimit, ∃ i, n ≤ i ∧
    i+1 ≤ horizon C k (p b.1) ∧ measured D p k w b (i+1) ≤ r * measured D p k w b i

theorem ratio_bound (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (s : Samples T p) {k : ℕ} {r : ℝ} (hr : 0 < r) (a : Ratio D p k r)
    {w : Raw C} (hw : w ∈ Future C) (i : ℕ) :
    stride (kernel D T) (fun t => shift t w) ((k:ℝ)*i) k ≤
      stride (kernel D T) (fun t => shift t w) 0 k * r^i := by
  have u (j : ℕ) : Tendsto (fun b => measured D p k w b j) latticeLimit
      (𝓝 (stride (kernel D T) (fun t => shift t w) ((k:ℝ)*j) k)) := by
    simp only [measured,orbit_unfold]
    exact variance_limit D c hp s hw (Nat.cast_nonneg k) (by positivity)
  have h : ∀ᶠ b in latticeLimit, Segment (measured D p k w b) (horizon C k (p b.1)) := by
    filter_upwards [visible_eventually D c hp k hw] with b v
    exact finite_segment D c p k hw b _ (front_visible v)
  simpa only [Nat.cast_zero,mul_zero] using moving_ratio hr u h (a w hw) i

theorem gap_from_ratio (c : WilsonTrajectory B C) (r : FixedPointReturns C V)
    (hp : StrictMono p) (h : ContinuumLimit D V p T) {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    {q : ℝ} (hq : 0 < q) (l : q ≤ 1) (z : q^m ≤ 1/16) (a : Ratio D p k q) :
    Disjoint (operatorEnergies T) (Ioo 0 (rate (m*(k:ℝ)))) := by
  obtain ⟨P⟩ := h.vacuumSectors
  have s := samples r hp h
  have b := reflection_form D c hp s
  have t : 0 < (m:ℝ)*k := by positivity
  have y : SparseBound D T (m*(k:ℝ)) := by
    intro w hw
    exact (path D s hw).group_steps b (Nat.cast_nonneg k) hq l z
      (ratio_bound D c hp s hq a hw)
  exact gap_of_phase_square h.reconstruction P t
    (phase_from_grid h.reconstruction s h.phaseCorrelations b t (sparse_grid s b t y))

/-- Eventual lower bounds in boxes give lower bounds in the
original iterated limit, at each sufficiently large fixed separation. -/
def ExponentialCost (D : WilsonData B C) (p : ℕ → ℕ) (k : ℕ) (w : Raw C) : Prop :=
  ∃ q A : ℝ, 1 < q ∧ 0 < A ∧ ∀ᶠ i : ℕ in atTop, ∀ᶠ b in latticeLimit,
    A * q^i ≤ sweepAt D p k i w b

theorem cost_obstruction (c : WilsonTrajectory B C) (r : FixedPointReturns C V)
    (hp : StrictMono p) (h : ContinuumLimit D V p T) {k : ℕ} (hk : 0 < k)
    (fail : ¬ Disjoint (operatorEnergies T) (Ioo 0 (rate k))) :
    ∃ w ∈ Future C, ExponentialCost D p k w := by
  obtain ⟨w,hw,_,q,A,n,hq,hA,e⟩ := box_obstruction c r hp h hk fail
  refine ⟨w,hw,q,A,hq,hA,?_⟩
  filter_upwards [eventually_ge_atTop n] with i hi
  filter_upwards [e,(horizon_large C hp hk).eventually (eventually_ge_atTop i)] with b z hb
  exact z i hi hb

section
variable {G : {g : GaugeGroup // g.IsSimple}}

/-- One choice per gauge group. Constants and successful subsequences
may depend on the word. The physical scale k must be common. -/
def SweepCertificate (M : NovemberModel G) : Prop :=
  ∃ (L : WilsonData M.free M.run.family) (U : PeriodPointTable M.run.family),
    FixedPointReturns M.run.family U ∧ ContinuumLimit L U M.indices M.hierarchy ∧
    ∃ k : ℕ, 0 < k ∧ ∀ w ∈ Future M.run.family, ¬ ExponentialCost L M.indices k w

theorem november_certificate (d : ∀ G, ∃ M : NovemberModel G, SweepCertificate M) :
    NovemberTarget := by
  intro G
  obtain ⟨M,D,V,r,h,k,hk,a⟩ := d G
  obtain ⟨b,j,e⟩ := M.spectrum_facts
  have t : 0 < (k:ℝ) := by exact_mod_cast hk
  refine ⟨M,b,j,e,rate k,rate_pos t,?_⟩
  by_contra f
  obtain ⟨w,hw,c⟩ := cost_obstruction M.realizes.1 r M.strict h hk f
  exact a _ hw c

theorem november_sweeps (construction : NovemberExistence)
    (bound : ∀ (g : GaugeGroup), g.IsSimple → ∀ {B : Maxwell.Reference g}
      {C : WilsonFamily g}, WilsonTrajectory B C → ∀ (D : WilsonData B C)
      (V : PeriodPointTable C) (p : ℕ → ℕ) (T : Hierarchy C), StrictMono p →
      FixedPointReturns C V → ContinuumLimit D V p T →
      ∃ k : ℕ, 0 < k ∧ ∀ w ∈ Future C, ¬ ExponentialCost D p k w) : NovemberTarget := by
  apply november_certificate
  intro G
  obtain ⟨M,_⟩ := november_models construction G id strictMono_id
  obtain ⟨D,V,r,h⟩ := M.limit
  exact ⟨M,D,V,r,h,bound _ G.property M.realizes.1 D V M.indices M.hierarchy M.strict r h⟩

end

end Reflected

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.gap_from_sweeps
#print axioms WilsonPublicCheck.Reflected.finite_segment
#print axioms WilsonPublicCheck.Reflected.weighted_limit
#print axioms WilsonPublicCheck.Reflected.box_obstruction
#print axioms WilsonPublicCheck.Reflected.gap_from_boxes
#print axioms WilsonPublicCheck.Reflected.gap_from_measured
#print axioms WilsonPublicCheck.Reflected.gap_from_ratio
#print axioms WilsonPublicCheck.Reflected.november_certificate
