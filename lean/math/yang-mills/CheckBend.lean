import CheckSlide
import CheckMatched

/-!
# A cutoff-scale curvature criterion for a continuum gap

All partition integrals have the same three spatial lengths and
coupling. The displaced time lengths are just four lattice steps
from the central length. The only cutoff factor outside the integrals
is the square of the inverse lattice spacing.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open PerturbativeMatching
open UnsolvedTargets (yangMillsGap)
namespace Reflected
open Wilson Wilson.ObservablePhases Mirror WilsonHankel WilsonDyadic
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

variable {g : GaugeGroup} {C : WilsonFamily g}
  {T : Hierarchy C} {B : Maxwell.Reference g} {D : WilsonData B C}
  {p : ℕ → ℕ} {V : PeriodPointTable C}

/-- A scaled second difference of partition integrals around the
half-period. It is nonnegative once the quarter-period exceeds two. -/
def timeBend (C : WilsonFamily g) (N m : ℕ) : ℝ :=
  ((C.denominator N).val:ℝ)^2 * Rectangle.curvature (C.period m * C.denominator N)
    C.haar (C.beta N m) (extent C N m) 2

theorem timeBend_nonneg (c : WilsonTrajectory B C) (N m : ℕ) (h : 2 < extent C N m) :
    0 ≤ timeBend C N m := by
  have := C.probability
  have := C.invariantHaar
  exact mul_nonneg (sq_nonneg _) (Rectangle.curvature_nonneg (extent_eq c N m) _ _ h)

theorem control_bend (D : WilsonData B C) (c : WilsonTrajectory B C) (p : ℕ → ℕ)
    {w : Raw C} (hw : w ∈ Future C) {k : ℕ} (hk : 0 < k) (b : ℕ × ℕ)
    (t : Visible C (orbit w (2*k) 2) (2*k) (p b.1) b.2)
    {A : ℕ} (d : A + 2*k ≤ quarter C (p b.1)) (i : 4*(2*k) ≤ quarter C (p b.1))
    (z : InSlab (blocks C b.2 A) (observable D (symmetric C) b.2 (p b.1) w))
    {K M : ℝ} (kp : 0 < K)
    (a : copies C.haar (extent C b.2 (p b.1)) (C.beta b.2 (p b.1))
      (observable D (symmetric C) b.2 (p b.1) w) ≤ K)
    (a' : copies C.haar (extent C b.2 (p b.1)) (C.beta b.2 (p b.1))
      (observable D (symmetric C) b.2 (p b.1) (shift (2*k : ℕ) w)) ≤ K)
    (o : ∀ r, r ≤ 4*(2*k) → GoodSlab C b.2 (p b.1)
      (later (blocks C b.2 r) (increment D b.2 (p b.1) (2*k) w)) M) :
    measured D p (2*k) (orbit w (2*k) 2) b (horizon C (2*k) (p b.1)) ^ 4 ≤
      (k:ℝ)^4 * (16*K*M) * timeBend C b.2 (p b.1) ^ 2 := by
  let N := b.2
  let m := p b.1
  let j := reach C (2*k) m
  let r := offset C (2*k) m
  let f := observable D (symmetric C) N m w
  have h : 0 < 2*k := by positivity
  have e := reach_eq c h m
  have v := o r e.2
  have q : extent C N m + blocks C N r = 2 * blocks C N j := by
    unfold extent blocks
    rw [← Nat.mul_add,e.1,mul_left_comm]
  have y : blocks C N (2*k) = 2*blocks C N k := by unfold blocks; ring
  have g : blocks C N A + 2*blocks C N k ≤ extent C N m := by
    rw [← y]
    unfold extent blocks
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ d
  have u : 2 < extent C N m := by
    have l : quarter C m ≤ extent C N m :=
      Nat.le_mul_of_pos_left _ (C.denominator N).pos
    exact lt_of_lt_of_le (by unfold m; omega) l
  have x : observable D (symmetric C) N m (shift (2*k : ℕ) w) =
      later (2*blocks C N k) f := by rw [observable_later D N m _ hw,y]
  have l : increment D N m (2*k) w = later (2*blocks C N k) f - f := by rw [increment,x]
  have := C.probability
  have := C.invariantHaar
  rw [x] at a'
  rw [l] at v
  have bnd := Rectangle.steps_fourth (extent_eq c N m) C.haar (C.beta N m) g (by decide) u
    (by decide) q (Nat.mul_le_mul_left _ (reach_small c h i)) z v.1 kp.le a a'
  have w := read_increment D c p hw (2*k) b t
  dsimp only at w bnd
  rw [w,l]
  apply bnd.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left v.2.2 (by positivity : 0 ≤ 16*K)) (sq_nonneg _))
    (by positivity : 0 ≤ (blocks C N k : ℝ)^4)).trans_eq
  simp only [timeBend,blocks,Nat.cast_mul,N,m]
  ring

def scaledBend (C : WilsonFamily g) (k N m : ℕ) : ℝ :=
  ((16:ℝ)^horizon C (2*k) m)^4 * timeBend C N m ^ 2

theorem bend_weighted (D : WilsonData B C) (c : WilsonTrajectory B C) (hp : StrictMono p)
    (s : Samples T p) {k : ℕ} (hk : 0 < k) {w : Raw C} (hw : w ∈ Future C) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ b in latticeLimit,
      (weighted D p (2*k) (orbit w (2*k) 2) b (horizon C (2*k) (p b.1)))^4 ≤
        H * scaledBend C k b.2 (p b.1) := by
  obtain ⟨A,_,u⟩ := fits_exists w
  obtain ⟨K,kp,a⟩ := copies_eventually D c hp s hw
  obtain ⟨J,jp,a'⟩ := copies_eventually D c hp s
    (shift_future hw (Nat.cast_nonneg (α := ℝ) (2*k)))
  obtain ⟨M,mp,y⟩ := all_offsets D c hp s (2*k) hw (4*(2*k))
  refine ⟨(k:ℝ)^4 * (16*(K+J)*M),by positivity,?_⟩
  filter_upwards [y,visible_eventually D c hp (2*k) (orbit_good hw (2*k) 2),
    (quarter_large C hp).eventually (eventually_ge_atTop (4*(2*k))),
    (quarter_large C hp).eventually (eventually_ge_atTop (A+2*k)),
    slab_eventually D hp hw u,a,a'] with b o t i d z v v'
  rw [weighted,mul_pow,scaledBend]
  apply (mul_le_mul_of_nonneg_left (control_bend D c p hw hk b t d i z
    (add_pos kp jp) (v.trans (le_add_of_nonneg_right jp.le))
    (v'.trans (le_add_of_nonneg_left kp.le)) o)
    (by positivity : 0 ≤ ((16:ℝ)^horizon C (2*k) (p b.1))^4)).trans_eq
  ring

/-- Conversely, a positive energy below the indicated rate forces the
rescaled determinant to diverge in the ordered limit. -/
theorem gapless_bend (c : WilsonTrajectory B C) (r : FixedPointReturns C V) (hp : StrictMono p)
    (h : ContinuumLimit D V p T) {k : ℕ} (hk : 0 < k)
    (fail : ¬ Disjoint (operatorEnergies T) (Ioo 0 (rate (2*k:ℕ)))) :
    Tendsto (fun b : ℕ × ℕ => scaledBend C k b.2 (p b.1)) latticeLimit atTop :=
  growth_of_fourth c r hp h (by positivity : 0 < 2*k)
    (bend_weighted D c hp (samples r hp h) hk) fail

def BendTest (C : WilsonFamily g) (k : ℕ) : Prop :=
  ∃ M : ℝ, ∃ᶠ m : ℕ in atTop, ∃ᶠ N : ℕ in atTop, scaledBend C k N m ≤ M

theorem matched_bend_select {G : {g : GaugeGroup // g.IsSimple}} {run : Construction G.val}
    (w : MatchedRun run) {k : ℕ} (hk : 0 < k) (e : BendTest run.family k) :
    ∃ M : MatchedModel G, M.run = run ∧ Disjoint M.spectrum (Ioo 0 (rate (2*k:ℕ))) := by
  obtain ⟨K,t⟩ := e
  obtain ⟨p,hp,y⟩ := extraction_of_frequently_atTop t
  let M : MatchedModel G := ⟨run,w,p,hp⟩
  refine ⟨M,rfl,?_⟩
  by_contra f
  have g := gapless_bend w.trajectory w.fixedPeriodLimits M.model.strict
    M.refinement.continuum hk f
  have s : ∃ᶠ b : ℕ × ℕ in latticeLimit,
      scaledBend run.family k b.2 (M.model.indices b.1) ≤ K := by
    apply (frequently_curry_iff _).mpr
    exact Eventually.frequently (Eventually.of_forall fun j => y ((run.refine p hp).indices j))
  obtain ⟨b,u,v⟩ := (s.and_eventually (g.eventually (eventually_gt_atTop K))).exists
  exact v.not_ge u



/-- A single pair of displacements, independent of the cutoff. -/
def ExponentialBend (C : WilsonFamily g) : Prop :=
  ∃ α K : ℝ, 0 < α ∧ 0 < K ∧ ∃ᶠ m : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
    |timeBend C N m| ≤ K * Real.exp (-α * (C.period m).val)

theorem bend_test_of_exponential (u : ExponentialBend C) :
    ∃ k : ℕ, 0 < k ∧ BendTest C k := by
  obtain ⟨α,K,ha,ht,e⟩ := u
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.log 16 / (8*α))
  have v := (div_lt_iff₀ (by positivity : 0 < 8*α)).mp hk
  refine ⟨k+1,by omega,K^2,e.mono ?_⟩
  intro m h
  refine h.mono ?_
  intro N t
  have y : Real.log 16 ≤ 2*(2*α)*(2*(k+1):ℕ) := by push_cast; linarith
  have b := pow_le_pow_left₀ (abs_nonneg _) t 2
  rw [sq_abs,mul_pow,← Real.exp_nat_mul] at b
  unfold scaledBend
  apply (mul_le_mul (scale_exp C _ m (by positivity : 0 < 2*α) y) b
    (sq_nonneg _) (Real.exp_pos _).le).trans_eq
  rw [mul_left_comm,← Real.exp_add,show 2*α*(C.period m).val +
    (↑(2:ℕ):ℝ)*(-α*(C.period m).val) = 0 by push_cast; ring,Real.exp_zero,mul_one]

/-- The criterion produces a gap for the very same matched construction.
No restriction on the dimension of its zero-energy subspace is used. -/
theorem matched_of_one_bend
    (source : ∀ g : GaugeGroup, g.IsSimple → ∃ run : Construction g,
      Nonempty (MatchedRun run) ∧ ExponentialBend run.family) : yangMillsGap := by
  apply matched_gap_iff.mpr
  intro G
  obtain ⟨run,⟨w⟩,t⟩ := source G.val G.property
  obtain ⟨k,hk,e⟩ := bend_test_of_exponential t
  obtain ⟨M,_,v⟩ := matched_bend_select (G := G) w hk e
  exact ⟨M,rate (2*k:ℕ),rate_pos (by positivity),v⟩

theorem matched_of_bend (construction : MatchingExistence)
    (estimate : ∀ g : GaugeGroup, g.IsSimple → ∀ {run : Construction g},
      MatchedRun run → ExponentialBend run.family) : yangMillsGap := by
  apply matched_of_one_bend
  intro g hg
  obtain ⟨run,⟨w⟩⟩ := construction g hg
  exact ⟨run,⟨w⟩,estimate g hg w⟩



end Reflected


end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.control_bend
#print axioms WilsonPublicCheck.Reflected.gapless_bend
#print axioms WilsonPublicCheck.Reflected.matched_bend_select
#print axioms WilsonPublicCheck.Reflected.bend_test_of_exponential
#print axioms WilsonPublicCheck.Reflected.matched_of_one_bend
#print axioms WilsonPublicCheck.Reflected.matched_of_bend
