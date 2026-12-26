import CheckSweeps

/-!
# Uniform decay of reflected increments in expanding periodic boxes

Translation invariance and reflection positivity give convexity of
the diagonal and of its second differences. The long end of a finite
segment wraps around to a fixed separation. Both endpoint bounds
therefore follow from ordinary convergence at separated points.

The inverse-square estimate holds simultaneously up to one eighth of
the physical period. The constants can depend on the point product.
In the limit, weighting half-step variances by their index plus one
and summing recovers the full diagonal minus its stationary part.
This does not establish exponential decay.
-/

set_option autoImplicit false

namespace Theory.WilsonHankel
open Real Set Filter Topology WilsonMoments
noncomputable section

/-- Weight each second difference by its position in the sequence. -/
def weightedSecond (q : ℕ → ℝ) (i : ℕ) := ((i:ℝ)+1)*secondDiff q i

theorem partial_second (q : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range m, weightedSecond q i = q 0 - q m - m*(q m-q (m+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,weightedSecond,secondDiff,Nat.cast_succ]
    ring

theorem mul_slope_bound {q : ℕ → ℝ} (a : Antitone q)
    (h : ∀ i, 0 ≤ secondDiff q i) (n : ℕ) :
    (n:ℝ)*(q n-q (n+1)) ≤ 2*(q (n/2)-q n) := by
  have f (j : ℕ) (t : j ≤ n) : (j:ℝ)*(q n-q (n+1)) ≤ q (n-j)-q n := by
    induction j with
    | zero => simp
    | succ j ih =>
      have u : DiscreteConvex q (n+1) := fun i _ => h i
      have e := u.slope (show n-(j+1) ≤ n from Nat.sub_le _ _) le_rfl
      rw [show n-(j+1)+1 = n-j by omega] at e
      rw [Nat.cast_succ]
      linarith only [ih (by omega),e]
  have m : (n:ℝ) ≤ 2*((n-n/2:ℕ):ℝ) := by
    exact_mod_cast (show n ≤ 2*(n-n/2) by omega)
  have b := f (n-n/2) (Nat.sub_le _ _)
  rw [show n-(n-n/2) = n/2 by omega] at b
  linarith only [b,mul_le_mul_of_nonneg_right m
    (sub_nonneg.mpr (a (Nat.le_succ n)))]

theorem sum_second {q : ℕ → ℝ} {L : ℝ}
    (h : ∀ i, 0 ≤ secondDiff q i) (l : Tendsto q atTop (𝓝 L)) :
    HasSum (weightedSecond q) (q 0 - L) := by
  obtain ⟨C,c⟩ := l.bddAbove_range
  have a : Antitone q := by
    refine convex_sparse (A := C) ?_ (Eventually.frequently (Eventually.of_forall ?_))
    · intro i
      have e := h i
      unfold secondDiff at e
      linarith only [e]
    · intro i
      exact c (mem_range_self (2*i))
  have v : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop (m*2)] with i hi
    omega
  have j : Tendsto (fun n : ℕ => (n:ℝ)*(q n-q (n+1))) atTop (𝓝 0) := by
    have r : Tendsto (fun n : ℕ => 2*(q (n/2)-q n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,sub_self,mul_zero] using
        (tendsto_const_nhds (x := (2:ℝ))).mul ((l.comp v).sub l)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds r
      (fun n => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (a (Nat.le_succ n))))
      (mul_slope_bound a h)
  apply (hasSum_iff_tendsto_nat_of_nonneg
    (fun i => show 0 ≤ weightedSecond q i from mul_nonneg (by positivity) (h i)) _).mpr
  simp_rw [partial_second]
  simpa only [sub_zero] using ((tendsto_const_nhds (x := q 0)).sub l).sub j

end
end Theory.WilsonHankel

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

def Fits (w : Raw C) (A : ℕ) := ∀ x ∈ w.map Prod.fst, time x < A

theorem fits_exists (w : Raw C) : ∃ A, 0 < A ∧ Fits w A := by
  have t : ∀ᶠ A : ℕ in atTop, ∀ x ∈ (w.map Prod.fst).toFinset, time x < A := by
    apply (eventually_all_finset _).mpr
    intro x _
    exact tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨A,a,l⟩ := (t.and (eventually_gt_atTop 0)).exists
  exact ⟨A,l,fun x hx => a x (List.mem_toFinset.mpr hx)⟩

def edge (C : WilsonFamily g) (A m : ℕ) := (C.period m).val / 2 - A

theorem edge_large (C : WilsonFamily g) (hp : StrictMono p) (A : ℕ) :
    ∀ᶠ j in atTop, 2*A ≤ (C.period (p j)).val :=
  (C.periodStrict.tendsto_atTop.comp hp.tendsto_atTop).eventually (eventually_ge_atTop _)

theorem edge_eq (c : WilsonTrajectory B C) {A m : ℕ} (u : 2*A ≤ (C.period m).val) :
    2*edge C A m + 2*A = (C.period m).val := by
  have v := c.periodFour m
  unfold edge
  omega

/-- The two sets of negative times are separated by the plane at −A. -/
theorem opposite_good (D : WilsonData B C) {w : Raw C} (hw : w ∈ Future C)
    {A : ℕ} (e : Fits w A) :
    Good (reflected D w ++ shift (-((2*A:ℕ):ℝ)) w) := by
  rw [Good,List.map_append,List.nodup_append']
  refine ⟨Good.reflected hw.1 D,Good.move hw.1 _,?_⟩
  intro x hx hx'
  rw [reflected_points] at hx
  rw [shifted_points] at hx'
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  obtain ⟨z,hz,q⟩ := List.mem_map.mp hx'
  have v := congrArg time q
  rw [flip_time,shift_time,Nat.cast_mul,Nat.cast_ofNat] at v
  linarith only [v,e y (List.mem_reverse.mp hy),e z hz]

def endNodes (C : WilsonFamily g) (A : ℕ) : Nodes :=
  fun N x => if time x < -(A:ℝ)
    then moved (WilsonTime.along (-((2*A:ℕ):ℝ))) (symmetric C) N x
    else symmetric C N x

theorem end_approx (C : WilsonFamily g) (A : ℕ) : Approx C (endNodes C A) := by
  intro x i
  by_cases e : time x < -(A:ℝ)
  · simp only [endNodes,ite_eq_left e]
    exact Approx.moved (symmetric_approx C) _ _ _
  · simp only [endNodes,ite_eq_right e]
    exact symmetric_approx C _ _

theorem inverse_step (C : WilsonFamily g) (N m k : ℕ) :
    node C (symmetric C) N m (WilsonTime.along (-(k:ℝ))) = - delta C N m k := by
  have z : node C (symmetric C) N m 0 = 0 := by
    funext i
    simp [node,symmetric,-PNat.mul_coe]
  have f : flip (WilsonTime.along k) = WilsonTime.along (-(k:ℝ)) := by
    have h : flip 0 = 0 := by ext i; simp [flip]
    simpa only [zero_add,h] using flip_sum k 0
  have e := step_node C N m k 0 (by simp [time])
  rw [zero_add,z,zero_add] at e
  rw [← f,symmetric_flip,e]
  funext i
  by_cases a : i = timeAxis <;> simp [timeMirror,delta,a,-PNat.mul_coe]

theorem delta_wrap (C : WilsonFamily g) (N m : ℕ) {a b : ℕ}
    (e : a+b = (C.period m).val) : -delta C N m b = delta C N m a := by
  symm
  apply eq_neg_of_add_eq_zero_left
  funext j
  by_cases t : j = timeAxis
  · subst j
    have q : (C.denominator N).val*a + (C.denominator N).val*b =
        (C.period m * C.denominator N).val := by
      rw [← Nat.mul_add,e,PNat.mul_coe,mul_comm]
    simp only [delta,Pi.add_apply,ite_true,Pi.zero_apply,← Nat.cast_add,q,ZMod.natCast_self]
  · simp [delta,t,-PNat.mul_coe]

theorem end_values (D : WilsonData B C) (c : WilsonTrajectory B C) {w : Raw C}
    (hw : w ∈ Future C) {A : ℕ} (u : Fits w A) (N m : ℕ) (a : 2*A ≤ (C.period m).val)
    (U : Configuration g (C.period m * C.denominator N)) :
    value C (endNodes C A) N m (shift (-((2*A:ℕ):ℝ)) w) U =
      value C (symmetric C) N m (shift ((2*edge C A m:ℕ):ℝ) w) U := by
  let b := WilsonTime.along (-((2*A:ℕ):ℝ))
  have t : value C (endNodes C A) N m (move b w) U =
      value C (moved b (symmetric C)) N m (move b w) U := by
    unfold value
    apply congrArg List.prod
    apply List.map_congr_left
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    have e : time (v.1 + b) < -(A:ℝ) := by
      unfold b
      rw [shift_time,Nat.cast_mul,Nat.cast_ofNat]
      linarith [u v.1 (List.mem_map_of_mem hv)]
    have r : node C (endNodes C A) N m (v.1 + b) =
        node C (moved b (symmetric C)) N m (v.1 + b) := by
      funext i
      simp only [node,endNodes,ite_eq_left e]
      rfl
    exact congrArg (fun p => C.insertion N m v.2 p U) r
  rw [show shift (-((2*A:ℕ):ℝ)) w = move b w from rfl,t,value_move D]
  unfold b
  rw [inverse_step,delta_wrap C N m (edge_eq c a),step_value D _ _ _ hw]

theorem end_reflected (D : WilsonData B C) {w : Raw C} {A : ℕ} (u : Fits w A)
    (N m : ℕ) (U : Configuration g (C.period m * C.denominator N)) :
    value C (endNodes C A) N m (reflected D w) U =
      value C (symmetric C) N m (reflected D w) U := by
  unfold value
  apply congrArg List.prod
  apply List.map_congr_left
  intro z hz
  have v : z.1 ∈ (reflected D w).map Prod.fst := List.mem_map_of_mem hz
  rw [reflected_points] at v
  obtain ⟨x,hx,e⟩ := List.mem_map.mp v
  have h : ¬ time z.1 < -(A:ℝ) := by
    rw [← e,flip_time]
    exact not_lt.mpr (neg_le_neg (u x (List.mem_reverse.mp hx)).le)
  have r : node C (endNodes C A) N m z.1 = node C (symmetric C) N m z.1 := by
    funext i
    simp only [node,endNodes,ite_eq_right h]
  exact congrArg (fun p => C.insertion N m z.2 p U) r

theorem orbit_transfer (D : WilsonData B C) (p : ℕ → ℕ) {w : Raw C} (a : w ∈ Future C)
    (k : ℕ) (b : ℕ × ℕ) (i j : ℕ) :
    kernelAt D p b (orbit w k (i+1)) (orbit w k j) =
      kernelAt D p b (orbit w k i) (orbit w k (j+1)) := by
  rw [orbit_next,orbit_next w k j]
  exact slide_kernel D p b k (orbit_good a k i) (orbit_good a k j)

def entry (D : WilsonData B C) (p : ℕ → ℕ) (w : Raw C) (b : ℕ × ℕ) :=
  diagonalAt (kernelAt D p b) (orbit w 1)

theorem end_entry (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (s : Samples T p) {w : Raw C} (hw : w ∈ Future C) {A : ℕ} (u : Fits w A) :
    Tendsto (fun b : ℕ × ℕ => entry D p w b (edge C A (p b.1))) latticeLimit
      (𝓝 (tracePair D T w (-((2*A:ℕ):ℝ)))) := by
  have a := s _ (end_approx C A) _ (opposite_good D hw u)
  apply ((Complex.continuous_re.tendsto _).comp a).congr'
  apply eventually_curry_iff.mpr
  filter_upwards [edge_large C hp A] with j hj
  filter_upwards [value_reflected D w] with N r
  let J := edge C A (p j)
  have z : entry D p w (j,N) J = kernelAt D p (j,N) w (shift ((2*J:ℕ):ℝ) w) := by
    rw [entry,diagonalAt,transfer_all (orbit_transfer D p hw 1 (j,N)),← two_mul]
    simp only [orbit,Nat.cast_zero,Nat.cast_one,one_mul,shift_zero]
  rw [z]
  simp only [J,Function.comp_apply,integralAt,value_append,end_reflected D u,
    end_values D c hw u N (p j) hj,r,kernelAt,WilsonPairing.reflect,observable,reversal,
    ContinuousMap.coe_mk]

def InsideTo (C : WilsonFamily g) (p : ℕ → ℕ) (w : Raw C) (A : ℕ) (b : ℕ × ℕ) : Prop :=
  ∀ i : ℕ, i ≤ edge C A (p b.1) →
    FrontOnly C (symmetric C) b.2 (p b.1) (orbit w 1 i)

theorem visible_to_edge (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    {w : Raw C} (hw : w ∈ Future C) {A : ℕ} (u : Fits w A) :
    ∀ᶠ b in latticeLimit, InsideTo C p w A b := by
  apply eventually_curry_iff.mpr
  filter_upwards [edge_large C hp A] with j hj
  have t : (2:ℝ)*edge C A (p j)+2*A = (C.period (p j)).val := by
    exact_mod_cast edge_eq c hj
  unfold InsideTo
  simp_rw [← Finset.mem_range_succ_iff]
  apply (eventually_all_finset _).mpr
  intro i hi
  have e : (i:ℝ) ≤ edge C A (p j) := by exact_mod_cast Finset.mem_range_succ_iff.mp hi
  have s (z : Spacetime × C.Token) (hz : z ∈ (orbit w 1 i).toFinset) :
      time z.1 < (C.period (p j)).val / (2:ℝ) - (0:ℕ) := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    rw [Nat.cast_zero,shift_time,Nat.cast_one,one_mul]
    linarith only [u _ (List.mem_map_of_mem hv),t,e]
  have a (x) (hx : x ∈ (orbit w 1 i).map Prod.fst) : ((0:ℕ):ℝ) < time x := by
    rw [Nat.cast_zero]
    exact (orbit_good hw 1 i).2 x hx
  filter_upwards [strip_fixed D c (symmetric_approx C) (p j) 0 a s] with N h
  exact fun U V l => h U V (l.mono strip_front)

theorem entry_convex (D : WilsonData B C) (c : WilsonTrajectory B C) (p : ℕ → ℕ)
    {w : Raw C} (hw : w ∈ Future C) {A : ℕ} {b : ℕ × ℕ} (u : InsideTo C p w A b) :
    DiscreteConvex (entry D p w b) (edge C A (p b.1)) := by
  apply diagonal_convex (orbit_transfer D p hw 1 b)
  intro i hi
  have v := u i (by omega)
  exact kernelAt_test D c p b 0 (u _ hi) v (u _ hi) v

theorem entry_bound (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (s : Samples T p) {w : Raw C} (hw : w ∈ Future C) {A : ℕ} (u : Fits w A) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ b in latticeLimit,
      ∀ i, i ≤ edge C A (p b.1) → entry D p w b i ≤ C₀ := by
  let t := tracePair D T w (-((2*A:ℕ):ℝ))
  let L := |kernel D T w w| + |t| + 1
  have l : kernel D T w w < L := by
    unfold L
    linarith [le_abs_self (kernel D T w w),abs_nonneg t]
  have r : t < L := by
    unfold L
    linarith [le_abs_self t,abs_nonneg (kernel D T w w)]
  refine ⟨L,by unfold L; positivity,?_⟩
  filter_upwards [visible_to_edge D c hp hw u,
    (kernel_limit D s hw hw).eventually (gt_mem_nhds l),
    (end_entry D c hp s hw u).eventually (gt_mem_nhds r)] with b a m n
  have z : entry D p w b 0 ≤ L := by
    simpa only [entry,diagonalAt,orbit,Nat.cast_zero,mul_zero,shift_zero] using m.le
  intro i hi
  exact (entry_convex D c p hw a).bound z n.le hi

theorem orbit_unit (w : Raw C) (a j : ℕ) : orbit w a j = orbit w 1 (a*j) := by
  simp only [orbit,Nat.cast_mul,Nat.cast_one,one_mul]

theorem unit_front {w : Raw C} {A a : ℕ} {b : ℕ × ℕ} (u : InsideTo C p w A b)
    {j : ℕ} (e : a*j ≤ edge C A (p b.1)) :
    FrontOnly C (symmetric C) b.2 (p b.1) (orbit w a j) := by
  rw [orbit_unit]
  exact u _ e

theorem orbit_even (w : Raw C) (a i : ℕ) : orbit w (2*a) i = orbit w a (2*i) := by
  rw [orbit_unit w (2*a),orbit_unit w a,show 2*a*i = a*(2*i) by ring]

theorem entry_second (D : WilsonData B C) (c : WilsonTrajectory B C) (p : ℕ → ℕ)
    {w : Raw C} (hw : w ∈ Future C) {A a : ℕ} {b : ℕ × ℕ} (u : InsideTo C p w A b)
    {j : ℕ} (v : a*(2*j+2) ≤ edge C A (p b.1)) :
    DiscreteConvex (secondDiff (diagonalAt (kernelAt D p b) (orbit w a))) (2*j) := by
  apply second_convex (orbit_transfer D p hw a b)
  intro i hi
  have f (r) (hr : r ≤ 2*j+2) := unit_front u ((Nat.mul_le_mul_left a hr).trans v)
  exact kernelAt_test D c p b 1 (f (i+4) (by omega)) (f (i+2) (by omega))
    (f (i+2) (by omega)) (f i (by omega))

/-- Spacing by an even number of physical units leaves a grid of
integer half-steps. No positivity of a half-link transfer is required. -/
theorem variance_second (D : WilsonData B C) (c : WilsonTrajectory B C) (p : ℕ → ℕ)
    {w : Raw C} (hw : w ∈ Future C) {A a : ℕ} {b : ℕ × ℕ} (u : InsideTo C p w A b)
    {i : ℕ} (v : a*(2*i+2) ≤ edge C A (p b.1)) :
    measured D p (2*a) w b i =
      secondDiff (diagonalAt (kernelAt D p b) (orbit w a)) (2*i) := by
  have e (r : ℕ) (hr : r ≤ i+1) :
      FrontOnly C (symmetric C) b.2 (p b.1) (orbit w (2*a) r) := by
    rw [orbit_even]
    exact unit_front u ((Nat.mul_le_mul_left a (by omega : 2*r ≤ 2*i+2)).trans v)
  rw [← orbit_pair D c p (2*a) hw b i (e i (by omega)) (e _ le_rfl),diffPair,
    orbit_even,orbit_even w a i,show 2*(i+1) = 2*i+2 by omega]
  exact transfer_cross (orbit_transfer D p hw a b) _ _ _ (by omega)

theorem square_estimate (D : WilsonData B C) (c : WilsonTrajectory B C) (p : ℕ → ℕ)
    {w : Raw C} (hw : w ∈ Future C) {A a : ℕ} {b : ℕ × ℕ} (u : InsideTo C p w A b)
    {C₀ : ℝ} (l : ∀ j, j ≤ edge C A (p b.1) → entry D p w b j ≤ C₀)
    {i : ℕ} (v : a*(2*(2*i)+2) ≤ edge C A (p b.1)) :
    (2*(i:ℝ)+1)^2 * measured D p (2*a) w b i ≤ 2*C₀ := by
  let q := diagonalAt (kernelAt D p b) (orbit w a)
  have e (j : ℕ) (h : j ≤ 2*(2*i)+2) : q j ≤ C₀ := by
    simpa only [q,entry,diagonalAt,← orbit_unit w a j] using
      l (a*j) ((Nat.mul_le_mul_left a h).trans v)
  have o : 0 ≤ q (2*i+1) := kernelAt_nonneg D c p b _
    (unit_front u ((Nat.mul_le_mul_left a (by omega : 2*i+1 ≤ 2*(2*i)+2)).trans v))
  have s := central_second (entry_second D c p hw u v)
  rw [Nat.cast_mul,Nat.cast_ofNat] at s
  rw [variance_second D c p hw u
    ((Nat.mul_le_mul_left a (by omega : 2*i+2 ≤ 2*(2*i)+2)).trans v)]
  apply s.trans
  linarith only [e 0 (by omega),e _ le_rfl,o]

theorem index_room (c : WilsonTrajectory B C) {A a m i : ℕ}
    (h : 4*(A+2*a) ≤ (C.period m).val) (hi : i ≤ horizon C (2*a) m) :
    a*(2*(2*i)+2) ≤ edge C A m := by
  have q := edge_eq c (show 2*A ≤ (C.period m).val by omega)
  have u : i*(2*a*8) ≤ (C.period m).val :=
    (Nat.mul_le_mul_right (2*a*8) hi).trans (Nat.div_mul_le_self _ _)
  rw [show i*(2*a*8) = 16*(a*i) by ring] at u
  rw [show a*(2*(2*i)+2) = 4*(a*i)+2*a by ring]
  omega

/-- Uniform power-law decay throughout an expanding part of the box.
The constant may depend on the word but is independent of both cutoffs,
the admissible separation and the even stride. -/
theorem inverse_square (D : WilsonData B C) (c : WilsonTrajectory B C)
    (hp : StrictMono p) (s : Samples T p) {w : Raw C} (hw : w ∈ Future C) :
    ∃ E : ℝ, 0 < E ∧ ∀ a : ℕ, ∀ᶠ b in latticeLimit,
      ∀ i, i ≤ horizon C (2*a) (p b.1) →
        (2*(i:ℝ)+1)^2 * measured D p (2*a) w b i ≤ E := by
  obtain ⟨A,_,u⟩ := fits_exists w
  obtain ⟨C₀,cp,l⟩ := entry_bound D c hp s hw u
  refine ⟨2*C₀,by positivity,?_⟩
  intro a
  have r : ∀ᶠ b : ℕ × ℕ in latticeLimit, 4*(A+2*a) ≤ (C.period (p b.1)).val := by
    apply eventually_curry_iff.mpr
    filter_upwards [(C.periodStrict.tendsto_atTop.comp hp.tendsto_atTop).eventually
      (eventually_ge_atTop (4*(A+2*a)))] with j hj
    exact Eventually.of_forall fun _ => hj
  filter_upwards [l,visible_to_edge D c hp hw u,r] with b e v t
  intro i hi
  exact square_estimate D c p hw v e (index_room c t hi)

/-- A bound on the entire sum over the expanding time interval.
Applying the pointwise inverse-square bound term by term would give
a divergent harmonic sum here. -/
theorem sum_estimate (D : WilsonData B C) (c : WilsonTrajectory B C) (p : ℕ → ℕ)
    {w : Raw C} (hw : w ∈ Future C) {A a : ℕ} {b : ℕ × ℕ} (u : InsideTo C p w A b)
    {C₀ : ℝ} (l : ∀ j, j ≤ edge C A (p b.1) → entry D p w b j ≤ C₀)
    {m : ℕ} (v : a*(2*(2*m)+2) ≤ edge C A (p b.1)) :
    ∑ i ∈ Finset.range (m+1), (2*(i:ℝ)+1)*measured D p (2*a) w b i ≤ 2*C₀ := by
  let q := diagonalAt (kernelAt D p b) (orbit w a)
  have v' (j : ℕ) (h : j ≤ 2*(2*m+1)) : a*j ≤ edge C A (p b.1) :=
    (Nat.mul_le_mul_left a (show j ≤ 2*(2*m)+2 by omega)).trans v
  have e (j : ℕ) (h : j ≤ 2*(2*m+1)) : q j ≤ C₀ := by
    simpa only [q,entry,diagonalAt,← orbit_unit w a j] using l (a*j) (v' j h)
  have o : 0 ≤ q (2*m+1) := kernelAt_nonneg D c p b _
    (unit_front u (v' _ (by omega)))
  have convex : DiscreteConvex q (2*(2*m+1)) := by
    apply diagonal_convex (orbit_transfer D p hw a b)
    intro i hi
    have f := unit_front u (v' (i+2) hi)
    have g := unit_front u (v' i (by omega))
    exact kernelAt_test D c p b 0 f g f g
  refine le_trans ?_ (le_trans convex.sum_even ?_)
  · apply Finset.sum_le_sum
    intro i hi
    have t := Finset.mem_range.mp hi
    rw [variance_second D c p hw u (v' (2*i+2) (by omega))]
  · linarith only [e 0 (by omega), e _ le_rfl, o]

theorem uniform_sum (D : WilsonData B C) (c : WilsonTrajectory B C)
    (hp : StrictMono p) (s : Samples T p) {w : Raw C} (hw : w ∈ Future C) :
    ∃ E : ℝ, 0 < E ∧ ∀ a m : ℕ, ∀ᶠ b in latticeLimit,
      ∑ i ∈ Finset.range (m+1), (2*(i:ℝ)+1)*measured D p (2*a) w b i ≤ E := by
  obtain ⟨A,_,u⟩ := fits_exists w
  obtain ⟨C₀,cp,l⟩ := entry_bound D c hp s hw u
  refine ⟨2*C₀,by positivity,?_⟩
  intro a m
  have r : ∀ᶠ b : ℕ × ℕ in latticeLimit,
      a*(2*(2*m)+2) ≤ edge C A (p b.1) := by
    apply eventually_curry_iff.mpr
    filter_upwards [(C.periodStrict.tendsto_atTop.comp hp.tendsto_atTop).eventually
      (eventually_ge_atTop (2*(a*(2*(2*m)+2)+A)))] with j hj
    exact Eventually.of_forall fun _ => by
      change a*(2*(2*m)+2) ≤ edge C A (p j)
      change 2*(a*(2*(2*m)+2)+A) ≤ (C.period (p j)).val at hj
      have t := edge_eq (m := p j) (A := A) c (by omega)
      omega
  filter_upwards [l,visible_to_edge D c hp hw u,r] with b e v t
  exact sum_estimate D c p hw v e t

/-- The stationary value in the unselected law is the integral of
the squared phase readings. It need not be the squared average. -/
def stationaryPart (T : Hierarchy C) (w : SeparatedWord C) :=
  ∫ χ, ‖signature T χ w‖^2 ∂T.phaseMeasure

theorem phase_diagonal (h : T.Reconstructed) (w : SeparatedWord C) :
    angle T w w = stationaryPart T w := by
  have e := integral_re (cross_integrable h w w)
  rw [RCLike.re_eq_complex_re] at e
  unfold angle crossRead stationaryPart
  rw [← e]
  apply integral_congr_ae
  refine ae_of_all _ fun χ => ?_
  simp only [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem trace_stationary (D : WilsonData B C) (h : T.Reconstructed) (l : Law D T)
    {w : Raw C} (hw : w ∈ Future C) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => tracePair D T w ((k:ℝ)*n)) atTop
      (𝓝 (stationaryPart T ⟨w,hw.1⟩)) := by
  let b : SeparatedWord C := ⟨w,hw.1⟩
  have a : Tendsto (fun n : ℕ => k*n) atTop atTop := by
    apply tendsto_atTop_mono (f := id) _ tendsto_id
    exact fun n => Nat.le_mul_of_pos_left n hk
  have u := (limit_two l b b).comp a
  rw [phase_diagonal h] at u
  simpa only [Function.comp_def,double_eq,Nat.cast_mul,tracePair,kernel,b] using u

theorem trace_second (D : WilsonData B C) (s : Samples T p) {w : Raw C} (hw : w ∈ Future C) (k i : ℕ) :
    secondDiff (fun n : ℕ => tracePair D T w ((k:ℝ)*n)) i =
      stride (kernel D T) (fun t => shift t w) ((k:ℝ)*i/2) k := by
  rw [(path D s hw).stride_eq (by positivity) (Nat.cast_nonneg k)]
  simp only [secondDiff,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring_nf

/-- Exact sum rule for the full sequence of reflected increments.
Only the public unselected limits and reflection positivity enter. -/
theorem sum_rule (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (s : Samples T p) (h : T.Reconstructed) (l : Law D T)
    {w : Raw C} (hw : w ∈ Future C) {k : ℕ} (hk : 0 < k) :
    HasSum (fun i : ℕ => ((i:ℝ)+1) *
      stride (kernel D T) (fun t => shift t w) ((k:ℝ)*i/2) k)
      (kernel D T w w - stationaryPart T ⟨w,hw.1⟩) := by
  let q := fun i : ℕ => tracePair D T w ((k:ℝ)*i)
  have a (i : ℕ) : 0 ≤ secondDiff q i := by
    rw [show secondDiff q i = _ from trace_second D s hw k i]
    exact (path D s hw).stride_positive (reflection_form D c hp s)
      (by positivity) (Nat.cast_nonneg _)
  have e : q 0 = kernel D T w w := by simp [q,tracePair,shift_zero]
  have t := sum_second a (trace_stationary D h l hw hk)
  rw [e] at t
  rw [show weightedSecond q = fun i : ℕ => ((i:ℝ)+1) *
      stride (kernel D T) (fun t => shift t w) ((k:ℝ)*i/2) k by
    funext i
    unfold weightedSecond q
    rw [trace_second D s hw]] at t
  exact t

end Reflected

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.end_entry
#print axioms WilsonPublicCheck.Reflected.entry_bound
#print axioms WilsonPublicCheck.Reflected.inverse_square
#print axioms WilsonPublicCheck.Reflected.sum_estimate
#print axioms WilsonPublicCheck.Reflected.uniform_sum
#print axioms WilsonPublicCheck.Reflected.sum_rule
