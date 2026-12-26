import CheckDecay
import CheckQuarter

/-!
# From a finite partition ratio to a continuum mass gap

No uniform control of the unreflected point fields is assumed.
Construct two nearby reflected pairs at fixed, separated spacetime
points. Convergence at these points bounds the four-copy integral
at every required separation by convexity. Integer translations of
the original word take care of the residue of the quarter period.

A failure of the desired spectral gap forces a rescaled partition
shortfall to tend to infinity in the order of limits of the public
construction. Conversely, an exponential upper bound along a single
cofinal sequence implies a gap in a selected continuum hierarchy.

The final implication is conditional and concerns one gauge group.
Neither the existence input nor the exponential estimate is postulated
in this module. The partition test fails for some groups with a disconnected
image, such as O(3) × {±1} in U(4). The proof is not part of this library.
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

open ComplexConjugate

/-- Physical and lattice lengths of the quarter period. -/
def quarter (C : WilsonFamily g) (m : ℕ) := (C.period m).val / 4
def blocks (C : WilsonFamily g) (N a : ℕ) := (C.denominator N).val * a
def extent (C : WilsonFamily g) (N m : ℕ) := blocks C N (quarter C m)

theorem period_eq (c : WilsonTrajectory B C) (m : ℕ) : (C.period m).val = 4*quarter C m :=
  (Nat.mul_div_cancel' (c.periodFour m)).symm

theorem extent_eq (c : WilsonTrajectory B C) (N m : ℕ) :
    (C.period m * C.denominator N).val = 4*extent C N m := by
  rw [PNat.mul_coe,period_eq c]
  unfold extent blocks
  ring

theorem quarter_large (C : WilsonFamily g) (hp : StrictMono p) :
    Tendsto (fun b : ℕ × ℕ => quarter C (p b.1)) latticeLimit atTop := by
  apply tendsto_atTop.mpr
  intro n
  apply eventually_curry_iff.mpr
  filter_upwards [(C.periodStrict.tendsto_atTop.comp hp.tendsto_atTop).eventually
    (eventually_ge_atTop (n * 4))] with j h
  exact Eventually.of_forall fun _ => (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr h

theorem delta_jump (C : WilsonFamily g) (N m k : ℕ) :
    delta C N m k = jump (C.period m * C.denominator N) (blocks C N k) := by
  funext i
  by_cases e : i = timeAxis <;>
    simp [jump,delta,blocks,e,Pi.single_eq_of_ne,-PNat.mul_coe]

theorem observable_later (D : WilsonData B C) (N m k : ℕ) {w : Raw C} (hw : w ∈ Future C) :
    observable D (symmetric C) N m (shift k w) =
      later (blocks C N k) (observable D (symmetric C) N m w) := by
  apply ContinuousMap.ext
  intro U
  have a := step_value D N m k hw U
  rw [delta_jump] at a
  exact a

theorem small_stencil (C : WilsonFamily g) (x : Spacetime) {A : ℕ} (hx : 0 < time x)
    (ht : time x < A) (m : ℕ) (h : A ≤ (C.period m).val) (z : Axis → ℤ) :
    ∀ᶠ N in atTop, 0 < height ((fun i => (z i : ZMod (C.period m * C.denominator N).val)) +
      node C (symmetric C) N m x) ∧
      height ((fun i => (z i : ZMod (C.period m * C.denominator N).val)) +
        node C (symmetric C) N m x) < blocks C N A := by
  let b := fun N => z timeAxis + symmetric C N x timeAxis
  have lim : Tendsto (fun N => C.mesh N * (b N : ℝ)) atTop (𝓝 (time x)) := by
    simpa only [b,time,Int.cast_add,mul_add,zero_mul,zero_add]
      using ((mesh_limit C).mul_const (z timeAxis : ℝ)).add (symmetric_approx C x timeAxis)
  filter_upwards [lim.eventually (isOpen_Ioo.mem_nhds
    (show time x ∈ Ioo (0:ℝ) A from ⟨hx,ht⟩))] with N e
  let d := (C.denominator N).val
  have dp : (0:ℝ) < d := by exact_mod_cast (C.denominator N).pos
  change 0 < (d : ℝ)⁻¹ * b N ∧ (d : ℝ)⁻¹ * b N < A at e
  have t := (lt_inv_mul_iff₀ dp).mp e.1
  have i : (0:ℤ) < b N := by exact_mod_cast (show (0:ℝ) < b N by linarith)
  have y : b N < (↑(d*A) : ℤ) := by exact_mod_cast (inv_mul_lt_iff₀ dp).mp e.2
  have u : (b N).toNat < (C.period m * C.denominator N).val := by
    rw [PNat.mul_coe,mul_comm]
    exact lt_of_lt_of_le (by omega : (b N).toNat < d*A) (Nat.mul_le_mul_left _ h)
  have k : ((fun i => (z i : ZMod (C.period m * C.denominator N).val)) +
      node C (symmetric C) N m x) timeAxis =
      ((b N).toNat : ZMod (C.period m * C.denominator N).val) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg i.le]
    simp only [b,Pi.add_apply,node,Int.cast_add]
  simp only [height,k,ZMod.val_natCast_of_lt u,blocks]
  change 0 < (b N).toNat ∧ (b N).toNat < d*A
  omega

theorem slab_eventually (D : WilsonData B C) (hp : StrictMono p)
    {w : Raw C} (hw : w ∈ Future C) {A : ℕ} (u : Fits w A) :
    ∀ᶠ b : ℕ × ℕ in latticeLimit, InSlab (blocks C b.2 A)
      (observable D (symmetric C) b.2 (p b.1) w) := by
  apply eventually_curry_iff.mpr
  filter_upwards [(C.periodStrict.tendsto_atTop.comp hp.tendsto_atTop).eventually
    (eventually_ge_atTop A)] with j hj
  have d : ∀ᶠ N in atTop, ∀ z ∈ w.toFinset, InSlab (blocks C N A)
      (observable D (symmetric C) N (p j) [z]) := by
    apply (eventually_all_finset w.toFinset).mpr
    intro z hz
    have y := List.mem_map_of_mem (f := Prod.fst) (List.mem_toFinset.mp hz)
    obtain ⟨S,k⟩ := D.regular.localSupport z.2
    have e := (eventually_all_finset S).mpr fun t _ =>
      small_stencil C z.1 (hw.2 _ y) (u _ y) _ hj t
    filter_upwards [e] with N t
    intro U V a
    simp only [observable,ContinuousMap.coe_mk,value,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one]
    apply k
    intro i hi r
    obtain ⟨x,hx,l⟩ := Finset.mem_image.mp hi
    have q := t x hx
    rw [l] at q
    exact a (Or.inl (interior _ _ _ q.1 q.2))
  filter_upwards [d] with N g
  intro U V e
  simp only [observable,ContinuousMap.coe_mk,value]
  apply congrArg List.prod
  apply List.map_congr_left
  intro z hz
  have a := g _ (List.mem_toFinset.mpr hz) U V e
  simpa only [observable,ContinuousMap.coe_mk,value,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one] using a

theorem quarter_slab (D : WilsonData B C) (hp : StrictMono p)
    {w : Raw C} (hw : w ∈ Future C) :
    ∀ᶠ b : ℕ × ℕ in latticeLimit, InSlab (extent C b.2 (p b.1))
      (observable D (symmetric C) b.2 (p b.1) w) := by
  obtain ⟨A,_,u⟩ := fits_exists w
  filter_upwards [slab_eventually D hp hw u,(quarter_large C hp).eventually (eventually_ge_atTop A)]
    with b h j
  exact h.mono (Nat.mul_le_mul_left _ j)

def twin (D : WilsonData B C) (w : Raw C) : Raw C := reflected D w ++ w

theorem twin_inside (D : WilsonData B C) {w : Raw C} (hw : w ∈ Future C)
    {A : ℕ} (u : Fits w A) : ∀ x ∈ (twin D w).map Prod.fst, time x ∈ Ioo (-(A:ℝ)) A := by
  intro x hx
  rw [twin,List.map_append,List.mem_append,reflected_points] at hx
  rcases hx with b|b
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp b
    have r := List.mem_reverse.mp hy
    rw [flip_time]
    exact ⟨neg_lt_neg (u y r),by linarith [hw.2 y r,u y r]⟩
  exact ⟨by linarith [hw.2 x b,u x b],u x b⟩

def fourWord (D : WilsonData B C) (w : Raw C) (A : ℕ) : Raw C :=
  twin D w ++ shift ((2*A:ℕ):ℝ) (twin D w)

theorem fourWord_good (D : WilsonData B C) {w : Raw C} (hw : w ∈ Future C)
    {A : ℕ} (u : Fits w A) : Good (fourWord D w A) := by
  have g : Good (twin D w) := disjoint_halves D hw hw
  rw [Good,fourWord,List.map_append,List.nodup_append']
  refine ⟨g,g.move _,?_⟩
  intro x hx hx'
  rw [shifted_points] at hx'
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx'
  have a := (twin_inside D hw u _ hx).2
  rw [shift_time,Nat.cast_mul,Nat.cast_ofNat] at a
  linarith only [a,(twin_inside D hw u _ hy).1]

def twinNodes (C : WilsonFamily g) (A : ℕ) : Nodes :=
  fun N x => if (A:ℝ) < time x then
    moved (WilsonTime.along ((2*A:ℕ):ℝ)) (symmetric C) N x else symmetric C N x

theorem twin_approx (C : WilsonFamily g) (A : ℕ) : Approx C (twinNodes C A) := by
  intro x i
  by_cases h : (A:ℝ) < time x
  · simp only [twinNodes,ite_eq_left h]
    exact Approx.moved (symmetric_approx C) _ _ _
  simp only [twinNodes,ite_eq_right h]
  exact symmetric_approx C _ _

theorem twin_value (D : WilsonData B C) {w : Raw C} (hw : w ∈ Future C)
    {A : ℕ} (u : Fits w A) (N m : ℕ) (U : Configuration g (C.period m * C.denominator N)) :
    value C (twinNodes C A) N m (twin D w) U =
      value C (symmetric C) N m (twin D w) U := by
  unfold value
  apply congrArg List.prod
  apply List.map_congr_left
  intro z hz
  have t := (twin_inside D hw u z.1 (List.mem_map_of_mem hz)).2
  have r : node C (twinNodes C A) N m z.1 = node C (symmetric C) N m z.1 := by
    funext i
    simp only [node,twinNodes,ite_eq_right (not_lt.mpr t.le)]
  exact congrArg (fun p => C.insertion N m z.2 p U) r

theorem twin_moved (D : WilsonData B C) {w : Raw C} (hw : w ∈ Future C)
    {A : ℕ} (u : Fits w A) (N m : ℕ) (U : Configuration g (C.period m * C.denominator N)) :
    value C (twinNodes C A) N m (shift ((2*A:ℕ):ℝ) (twin D w)) U =
      value C (symmetric C) N m (twin D w)
        (advance g _ (2*blocks C N A) U) := by
  let b := WilsonTime.along ((2*A:ℕ):ℝ)
  have t : value C (twinNodes C A) N m (move b (twin D w)) U =
      value C (moved b (symmetric C)) N m (move b (twin D w)) U := by
    unfold value
    apply congrArg List.prod
    apply List.map_congr_left
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    have e : (A:ℝ) < time (v.1 + b) := by
      unfold b
      rw [shift_time,Nat.cast_mul,Nat.cast_ofNat]
      linarith only [(twin_inside D hw u v.1 (List.mem_map_of_mem hv)).1]
    have r : node C (twinNodes C A) N m (v.1 + b) =
        node C (moved b (symmetric C)) N m (v.1+b) := by
      funext i
      simp only [node,twinNodes,ite_eq_left e]
      rfl
    exact congrArg (fun p => C.insertion N m v.2 p U) r
  have y := step_node C N m (2*A) 0 (by simp [time])
  have z : node C (symmetric C) N m 0 = 0 := by
    funext i
    simp [node,symmetric,-PNat.mul_coe]
  have d : blocks C N (2*A) = 2*blocks C N A := by unfold blocks; ring
  rw [zero_add,z,zero_add,delta_jump,d] at y
  rw [show shift ((2*A:ℕ):ℝ) (twin D w) = move b (twin D w) from rfl,t,value_move D]
  unfold b
  rw [y]
  rfl

theorem near_four (D : WilsonData B C) (s : Samples T p)
    {w : Raw C} (hw : w ∈ Future C) {A : ℕ} (u : Fits w A) :
    Tendsto (fun b : ℕ × ℕ => together C.haar (C.beta b.2 (p b.1))
      (observable D (symmetric C) b.2 (p b.1) w) (2*blocks C b.2 A)) latticeLimit
      (𝓝 (ObservablePhases.read T none (fourWord D w A)).re) := by
  have t := s _ (twin_approx C A) _ (fourWord_good D hw u)
  apply ((Complex.continuous_re.tendsto _).comp t).congr'
  apply eventually_curry_iff.mpr
  filter_upwards with j
  filter_upwards [value_reflected D w] with N h
  have e (U : Configuration g (C.period (p j) * C.denominator N)) :
      value C (symmetric C) N (p j) (twin D w) U =
        matched (observable D (symmetric C) N (p j) w) U := by
    rw [twin,value_append,h,mul_comm]
    rfl
  simp only [Function.comp_apply,integralAt,fourWord,value_append,
    twin_value D hw u,twin_moved D hw u,e,together]

/-- Fourth moments of all fixed, separated, positive-time words are
bounded on the growing boxes. The bound can depend on the word.
No single-site absolute moment bound is required. -/
theorem copies_eventually (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (s : Samples T p) {w : Raw C} (hw : w ∈ Future C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ b : ℕ × ℕ in latticeLimit,
      copies C.haar (extent C b.2 (p b.1)) (C.beta b.2 (p b.1))
        (observable D (symmetric C) b.2 (p b.1) w) ≤ K := by
  obtain ⟨A,_,u⟩ := fits_exists w
  let z := (ObservablePhases.read T none (fourWord D w A)).re
  have v : z < |z|+1 := by linarith [le_abs_self z]
  refine ⟨|z|+1,by positivity,?_⟩
  have := C.probability
  have := C.invariantHaar
  filter_upwards [slab_eventually D hp hw u,(quarter_large C hp).eventually (eventually_ge_atTop A),
    (near_four D s hw u).eventually (gt_mem_nhds v)] with b a i t
  exact (copies_bound C.haar (extent_eq c b.2 (p b.1)) _
    (s := blocks C b.2 A) (Nat.mul_le_mul_left _ i) a).trans t.le

def increment (D : WilsonData B C) (N m k : ℕ) (w : Raw C) :=
  observable D (symmetric C) N m (shift k w) - observable D (symmetric C) N m w

theorem inc_mean (D : WilsonData B C) (N m k : ℕ) {w : Raw C} (hw : w ∈ Future C) :
    (∫ U, increment D N m k w U ∂wilsonLaw g (C.period m * C.denominator N)
      (C.beta N m) C.haar) = 0 := by
  have := C.probability
  have := C.invariantHaar
  let l := C.period m * C.denominator N
  let μ := wilsonLaw g l (C.beta N m) C.haar
  have : IsProbabilityMeasure μ := by
    rw [show μ = _ from law_eq l (C.beta N m) C.haar]
    exact tilt_prob _ _ (density_pos _)
  have d (u : Raw C) : Integrable (observable D (symmetric C) N m u) μ :=
    (observable D (symmetric C) N m u).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (integral_sub (d (shift k w)) (d w)).trans (sub_eq_zero.mpr ?_)
  exact step_mean D (fun _ => m) (0,N) k hw

def GoodSlab (C : WilsonFamily g) (N m : ℕ)
    (a : C(Configuration g (C.period m * C.denominator N),ℂ)) (K : ℝ) :=
  InSlab (extent C N m) a ∧ copies C.haar (extent C N m) (C.beta N m) a ∈ Icc 0 K

theorem GoodSlab.mono {N m : ℕ} {a : C(Configuration g (C.period m * C.denominator N),ℂ)}
    {K M : ℝ} (s : GoodSlab C N m a K) (h : K ≤ M) : GoodSlab C N m a M :=
  ⟨s.1,s.2.1,s.2.2.trans h⟩

theorem inc_bounded (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (s : Samples T p) (k : ℕ) {w : Raw C} (hw : w ∈ Future C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ b : ℕ × ℕ in latticeLimit,
      GoodSlab C b.2 (p b.1) (increment D b.2 (p b.1) k w) K := by
  have hs := shift_future hw (Nat.cast_nonneg (α := ℝ) k)
  obtain ⟨K,kp,hk⟩ := copies_eventually D c hp s hs
  obtain ⟨M,mp,hm⟩ := copies_eventually D c hp s hw
  refine ⟨8*(K+M),by positivity,?_⟩
  have := C.probability
  have := C.invariantHaar
  filter_upwards [quarter_slab D hp hs,quarter_slab D hp hw,hk,hm] with b a e r t
  have h := extent_eq c b.2 (p b.1)
  refine ⟨a.sub e,copies_nonneg C.haar h _ (a.sub e),?_⟩
  exact (copies_sub C.haar h _ a e).trans (mul_le_mul_of_nonneg_left (add_le_add r t) (by norm_num))

theorem later_inc (D : WilsonData B C) (N m k r : ℕ) {w : Raw C} (hw : w ∈ Future C) :
    later (blocks C N r) (increment D N m k w) = increment D N m k (shift r w) := by
  have h := observable_later D N m r (shift_future hw (Nat.cast_nonneg (α := ℝ) k))
  rw [shift_shift,add_comm (k:ℝ) (r:ℝ),← shift_shift] at h
  rw [increment,increment,h,observable_later D N m r hw]
  rfl

theorem all_offsets (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (s : Samples T p) (k : ℕ) {w : Raw C} (hw : w ∈ Future C) (R : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ b : ℕ × ℕ in latticeLimit, ∀ r, r ≤ R →
      GoodSlab C b.2 (p b.1) (later (blocks C b.2 r) (increment D b.2 (p b.1) k w)) K := by
  have u (r : ℕ) := inc_bounded D c hp s k (shift_future hw (Nat.cast_nonneg (α := ℝ) r))
  choose K h v using u
  refine ⟨∑ i ∈ Finset.range (R+1), K i,Finset.sum_pos (fun i _ => h i)
    ⟨0,Finset.mem_range.mpr (by omega)⟩,?_⟩
  have g := (eventually_all_finset (Finset.range (R+1))).mpr fun i _ => v i
  filter_upwards [g] with b e r hr
  rw [later_inc D _ _ _ _ hw]
  have a := Finset.mem_range.mpr (show r < R+1 by omega)
  exact (e r a).mono (Finset.single_le_sum (fun i _ => (h i).le) a)

/-- Use two extra steps to keep both words strictly inside their
slabs for every possible residue of the physical period. -/
def reach (C : WilsonFamily g) (k m : ℕ) := k * (horizon C k m + 2)
def offset (C : WilsonFamily g) (k m : ℕ) := 2*reach C k m - quarter C m

theorem reach_eq (c : WilsonTrajectory B C) {k : ℕ} (hk : 0 < k) (m : ℕ) :
    quarter C m + offset C k m = 2*reach C k m ∧ offset C k m ≤ 4*k := by
  have a := Nat.div_mul_le_self (C.period m).val (k*8)
  have b := Nat.mod_lt (C.period m).val (show 0 < k*8 by positivity)
  have t := Nat.mod_add_div (C.period m).val (k*8)
  rw [mul_comm ((C.period m).val / (k*8)),mul_right_comm k 8] at a
  rw [mul_right_comm k 8] at t
  have h := period_eq c m
  unfold offset reach horizon
  rw [mul_add]
  omega

theorem reach_small (c : WilsonTrajectory B C) {k m : ℕ} (hk : 0 < k)
    (t : 4*k ≤ quarter C m) : reach C k m ≤ quarter C m := by
  have := reach_eq c hk m
  omega

theorem read_increment (D : WilsonData B C) (c : WilsonTrajectory B C) (p : ℕ → ℕ)
    {w : Raw C} (hw : w ∈ Future C) (k : ℕ) (b : ℕ × ℕ)
    (t : Visible C (orbit w k 2) k (p b.1) b.2) :
    let N := b.2
    let m := p b.1
    let l := C.period m * C.denominator N
    let a := later (blocks C N (reach C k m)) (increment D N m k w)
    measured D p k (orbit w k 2) b (horizon C k m) =
      WilsonPairing.reflect (wilsonLaw g l (C.beta N m) C.haar) (reversal g l) a a := by
  let N := b.2
  let m := p b.1
  let i := horizon C k m
  let j := reach C k m
  let R := observable D (symmetric C) N m
  have v : orbit (orbit w k 2) k i = shift j w := by
    simp only [orbit,shift_shift,j,reach,i,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    congr 1
    ring
  have o := orbit_pair D c p k (orbit_good hw k 2) b i (front_visible t _ (Nat.le_succ _))
    (front_visible t _ le_rfl)
  have e : R (orbit (orbit w k 2) k (i+1)) - R (orbit (orbit w k 2) k i) =
      later (blocks C N j) (increment D N m k w) := by
    rw [orbit_next,v,later_inc D N m k j hw]
    rfl
  let l := C.period m * C.denominator N
  let μ := wilsonLaw g l (C.beta N m) C.haar
  have := C.probability
  have : IsProbabilityMeasure μ := by
    unfold μ
    rw [law_eq]
    exact tilt_prob _ _ (density_pos _)
  change measured D p k (orbit w k 2) b i = WilsonPairing.reflect μ (reversal g l)
    (later (blocks C N j) (increment D N m k w)) (later (blocks C N j) (increment D N m k w))
  rw [← o,← e,WilsonPairing.sub_left,WilsonPairing.sub_right,WilsonPairing.sub_right]
  rfl

/-- A pure number from two finite partition integrals. It uses the
same spatial links and coupling on the two time extents. -/
def vacuumError (C : WilsonFamily g) (N m : ℕ) : ℝ := by
  have := C.probability
  exact shortfall (C.period m * C.denominator N) C.haar (extent C N m) (C.beta N m)

theorem vacuum_range (c : WilsonTrajectory B C) (N m : ℕ) :
    vacuumError C N m ∈ Icc (0:ℝ) 1 := by
  have := C.probability
  have := C.invariantHaar
  exact shortfall_bounds C.haar (extent_eq c N m) _

theorem control_box (D : WilsonData B C) (c : WilsonTrajectory B C) (p : ℕ → ℕ)
    {w : Raw C} (hw : w ∈ Future C) {k : ℕ} (hk : 0 < k) (b : ℕ × ℕ)
    (t : Visible C (orbit w k 2) k (p b.1) b.2)
    (i : 4*k ≤ quarter C (p b.1)) {K : ℝ} (kp : 0 < K)
    (a : ∀ r, r ≤ 4*k → GoodSlab C b.2 (p b.1)
      (later (blocks C b.2 r) (increment D b.2 (p b.1) k w)) K) :
    measured D p k (orbit w k 2) b (horizon C k (p b.1)) ^ 4 ≤
      128 * K * K * vacuumError C b.2 (p b.1) := by
  let N := b.2
  let m := p b.1
  let j := reach C k m
  let r := offset C k m
  let f := increment D N m k w
  have e := reach_eq c hk m
  have z : later (blocks C N 0) f = f := by
    apply ContinuousMap.ext
    intro U
    simp [later,blocks,advance_zero]
  have s : GoodSlab C N m f K := z ▸ a 0 (Nat.zero_le _)
  have v := a r e.2
  have q : extent C N m + blocks C N r = 2 * blocks C N j := by
    unfold extent blocks
    rw [← Nat.mul_add,e.1,mul_left_comm]
  have := C.probability
  have := C.invariantHaar
  have u := finite_fourth C.haar (extent_eq c N m) (C.beta N m) q
    (Nat.mul_le_mul_left _ (reach_small c hk i)) s.1 v.1 (inc_mean D N m k hw)
  have y := read_increment D c p hw k b t
  dsimp only at y
  rw [y]
  apply u.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left s.2.2 (by norm_num)) v.2.2 v.2.1 (by positivity))
    (vacuum_range c N m).1

theorem sparse_back (D : WilsonData B C) (T : Hierarchy C) (w : Raw C) (k : ℕ)
    (a : sparse (kernel D T) (fun t => shift t (orbit w k 2)) k) :
    sparse (kernel D T) (fun t => shift t w) k := by
  obtain ⟨M,u⟩ := a
  refine ⟨M * 16^2,frequently_atTop.mpr ?_⟩
  intro n
  obtain ⟨i,hi,e⟩ := frequently_atTop.mp u n
  refine ⟨i+2,by omega,?_⟩
  have h : (k:ℝ)*((i+2:ℕ):ℝ) = k*(2:ℕ) + k*(i:ℝ) := by push_cast; ring
  rw [h,show M * 16^2 * (1/16:ℝ)^(i+2) = M * (1/16:ℝ)^i by rw [pow_add]; ring]
  simpa only [stride,orbit,shift_shift,add_assoc] using e

theorem gap_of_sparse (c : WilsonTrajectory B C) (r : FixedPointReturns C V) (hp : StrictMono p)
    (h : ContinuumLimit D V p T) {k : ℕ} (hk : 0 < k) (u : SparseBound D T k) :
    Disjoint (operatorEnergies T) (Ioo 0 (rate k)) := by
  obtain ⟨P⟩ := h.vacuumSectors
  have s := samples r hp h
  have q := sparse_grid s (reflection_form D c hp s) (by positivity : 0 < (k:ℝ)) u
  exact gap_of_phase_square h.reconstruction P (by positivity : 0 < (k:ℝ))
    (phase_from_grid h.reconstruction s h.phaseCorrelations (reflection_form D c hp s)
      (by positivity) q)

def scaledError (C : WilsonFamily g) (k N m : ℕ) :=
  ((16:ℝ)^horizon C k m)^4 * vacuumError C N m

theorem partition_weighted (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (s : Samples T p) {k : ℕ} (hk : 0 < k) {w : Raw C} (hw : w ∈ Future C) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ b in latticeLimit,
      (weighted D p k (orbit w k 2) b (horizon C k (p b.1)))^4 ≤
        A * scaledError C k b.2 (p b.1) := by
  obtain ⟨K,kp,y⟩ := all_offsets D c hp s k hw (4*k)
  refine ⟨128*K*K,by positivity,?_⟩
  filter_upwards [y,visible_eventually D c hp k (orbit_good hw k 2),
    (quarter_large C hp).eventually (eventually_ge_atTop (4*k))] with b a t i
  rw [weighted,mul_pow,scaledError]
  apply (mul_le_mul_of_nonneg_left (control_box D c p hw hk b t i kp a)
    (by positivity : 0 ≤ ((16:ℝ)^horizon C k (p b.1))^4)).trans_eq
  ring

/-- For any upper bound on the rescaled fourth moments, failure of
the gap forces divergence in the ordered lattice limit. Constants
multiplying the bound may depend on the word. -/
theorem growth_of_fourth (c : WilsonTrajectory B C) (r : FixedPointReturns C V)
    (hp : StrictMono p) (h : ContinuumLimit D V p T) {k : ℕ} (hk : 0 < k)
    {E : ℕ × ℕ → ℝ}
    (a : ∀ {w : Raw C}, w ∈ Future C → ∃ A : ℝ, 0 < A ∧ ∀ᶠ b in latticeLimit,
      (weighted D p k (orbit w k 2) b (horizon C k (p b.1)))^4 ≤ A * E b)
    (fail : ¬ Disjoint (operatorEnergies T) (Ioo 0 (rate k))) :
    Tendsto E latticeLimit atTop := by
  have t : ¬ SparseBound D T k := fun u => fail (gap_of_sparse c r hp h hk u)
  unfold SparseBound at t
  push Not at t
  obtain ⟨w,hw,o⟩ := t
  have s := samples r hp h
  obtain ⟨A,ha,a⟩ := a hw
  obtain ⟨q,B,n,hq,hB,y⟩ := (box_alternative D c hp s k (orbit_good hw k 2)).resolve_left
    (fun e => o (sparse_back D T w k e))
  have g := horizon_large C hp hk
  have l : Tendsto (fun b : ℕ × ℕ => q ^ horizon C k (p b.1)) latticeLimit atTop :=
    Tendsto.comp (tendsto_pow_atTop_atTop_of_one_lt hq) g
  have d : Tendsto (fun x : ℝ => x ^ 4) atTop atTop := tendsto_pow_atTop (by decide)
  have e := Tendsto.atTop_div_const ha (Tendsto.comp d (Tendsto.const_mul_atTop hB l))
  refine tendsto_atTop_mono' _ ?_ e
  filter_upwards [g.eventually (eventually_ge_atTop n),y,a] with b t u v
  exact (div_le_iff₀ ha).mpr ((pow_le_pow_left₀
    (mul_nonneg hB.le (pow_nonneg (zero_lt_one.trans hq).le _)) (u _ t le_rfl) 4).trans
      (v.trans_eq (mul_comm _ _)))

theorem gapless_growth (c : WilsonTrajectory B C) (r : FixedPointReturns C V) (hp : StrictMono p)
    (h : ContinuumLimit D V p T) {k : ℕ} (hk : 0 < k)
    (fail : ¬ Disjoint (operatorEnergies T) (Ioo 0 (rate k))) :
    Tendsto (fun b : ℕ × ℕ => scaledError C k b.2 (p b.1)) latticeLimit atTop := by
  exact growth_of_fourth c r hp h hk (partition_weighted D c hp (samples r hp h) hk) fail

/-- A condition on the family alone, with the volume and mesh
quantifiers in that order. -/
def PartitionTest (C : WilsonFamily g) (k : ℕ) : Prop :=
  ∃ M : ℝ, ∃ᶠ m : ℕ in atTop, ∃ᶠ N : ℕ in atTop, scaledError C k N m ≤ M

theorem gap_from_partition (c : WilsonTrajectory B C) (r : FixedPointReturns C V)
    (hp : StrictMono p) (h : ContinuumLimit D V p T) {k : ℕ} (hk : 0 < k)
    (e : ∃ M : ℝ, ∃ᶠ b : ℕ × ℕ in latticeLimit, scaledError C k b.2 (p b.1) ≤ M) :
    Disjoint (operatorEnergies T) (Ioo 0 (rate k)) := by
  by_contra f
  obtain ⟨M,t⟩ := e
  obtain ⟨b,u,v⟩ := (t.and_eventually ((gapless_growth c r hp h hk f).eventually
    (eventually_gt_atTop M))).exists
  exact v.not_ge u

theorem partition_select {G : {g : GaugeGroup // g.IsSimple}}
    {B : Maxwell.Reference G.val} {run : Construction G.val}
    (r : run.Realizes B) (D : WilsonData B run.family) (V : PeriodPointTable run.family)
    (f : FixedPointReturns run.family V)
    (a : ∀ (p : ℕ → ℕ) (hp : StrictMono p), let u := run.refine p hp
      ContinuumLimit D V (p ∘ u.indices) u.hierarchy)
    {k : ℕ} (hk : 0 < k) (e : PartitionTest run.family k) :
    ∃ M : NovemberModel G, Disjoint (operatorEnergies M.hierarchy) (Ioo 0 (rate k)) := by
  obtain ⟨K,t⟩ := e
  obtain ⟨p,hp,y⟩ := extraction_of_frequently_atTop t
  let M : NovemberModel G := ⟨B,run,r,p,hp⟩
  refine ⟨M,gap_from_partition r.1 f M.strict (a p hp) hk ⟨K,?_⟩⟩
  apply (frequently_curry_iff _).mpr
  exact Eventually.frequently (Eventually.of_forall fun j => y ((run.refine p hp).indices j))

/-- The new analytic input here has no field labels, hierarchy, phases
or Wightman theory. In particular the choice of volume subsequence is
made after inspecting only finite Boltzmann integrals. -/
theorem november_from_partitions {G : {g : GaugeGroup // g.IsSimple}}
    (construction : ∃ (B : Maxwell.Reference G.val) (run : Construction G.val), run.Realizes B)
    (estimate : ∀ {B : Maxwell.Reference G.val} {run : Construction G.val},
      run.Realizes B → ∃ k : ℕ, 0 < k ∧ PartitionTest run.family k) :
    ∃ M : NovemberModel G, ∃ Δ : ℝ, 0 < Δ ∧
      Disjoint (operatorEnergies M.hierarchy) (Ioo 0 Δ) := by
  obtain ⟨B,run,a⟩ := construction
  obtain ⟨D,V,r,h⟩ := a.2
  obtain ⟨k,hk,e⟩ := estimate a
  obtain ⟨M,v⟩ := partition_select (G := G) a D V r h hk e
  exact ⟨M,rate k,rate_pos (by positivity),v⟩

def ExponentialShortfall (C : WilsonFamily g) : Prop :=
  ∃ α K : ℝ, 0 < α ∧ 0 < K ∧ ∃ᶠ m : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
    vacuumError C N m ≤ K * Real.exp (-α * (C.period m).val)

theorem scale_exp (C : WilsonFamily g) (k m : ℕ) {α : ℝ} (ha : 0 < α)
    (h : Real.log 16 ≤ 2 * α * k) :
    ((16:ℝ)^horizon C k m)^4 ≤ Real.exp (α * (C.period m).val) := by
  have t : (horizon C k m:ℝ) * (k*8) ≤ (C.period m).val := by
    exact_mod_cast Nat.div_mul_le_self (C.period m).val (k*8)
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (horizon C k m)),
    mul_le_mul_of_nonneg_left t ha.le]

theorem test_of_exponential (u : ExponentialShortfall C) :
    ∃ k : ℕ, 0 < k ∧ PartitionTest C k := by
  obtain ⟨α,K,ha,ht,e⟩ := u
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.log 16 / (2*α))
  have v := (div_lt_iff₀ (by positivity : 0 < 2*α)).mp hk
  refine ⟨k+1,by omega,K,e.mono ?_⟩
  intro m h
  refine h.mono ?_
  intro N t
  have y : Real.log 16 ≤ 2*α*(k+1:ℕ) := by rw [Nat.cast_succ]; linarith
  unfold scaledError
  apply (mul_le_mul_of_nonneg_left t (by positivity :
    0 ≤ ((16:ℝ)^horizon C (k+1) m)^4)).trans
  apply (mul_le_mul_of_nonneg_right (scale_exp C (k+1) m ha y) (by positivity :
    0 ≤ K * Real.exp (-α * (C.period m).val))).trans_eq
  rw [mul_left_comm,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,mul_one]

end Reflected

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.copies_eventually
#print axioms WilsonPublicCheck.Reflected.control_box
#print axioms WilsonPublicCheck.Reflected.gapless_growth
#print axioms WilsonPublicCheck.Reflected.gap_from_partition
#print axioms WilsonPublicCheck.Reflected.november_from_partitions
#print axioms WilsonPublicCheck.Reflected.test_of_exponential
