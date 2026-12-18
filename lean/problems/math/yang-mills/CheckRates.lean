import CheckBend
import math.WilsonSubdivision
import math.WilsonRates

/-!
# Quantitative gap estimates and a constraint from nontriviality

The continuum spacing of a test grid can be arbitrarily small even
though every displacement used on the lattice is an integer multiple
of the inverse mesh. A positive continuum energy bounds the possible
exponential rates along that same refinement.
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

/-- Resample the limiting path on a rational grid, keeping the finite
observations on the original integer grid. -/
theorem sparse_from_rescaled (D : WilsonData B C) (c : WilsonTrajectory B C)
    (hp : StrictMono p) (s : Samples T p) {k t : ℕ} (hk : 0 < k) (ht : 0 < t)
    {w : Raw C} (hw : w ∈ Future C) {A : ℝ}
    (a : ∃ᶠ b in latticeLimit,
      ((16:ℝ)^(t*horizon C k (p b.1)) *
        measured D p k (orbit w k 2) b (horizon C k (p b.1)))^4 ≤ A) :
    sparse (kernel D T) (fun u => shift u w) ((k:ℝ)/t) := by
  apply (path D s hw).sparse_of_endpoint (reflection_form D c hp s) (by positivity)
    ht 2 _ _ (horizon_large C hp hk) a
  · intro i
    have d := variance_limit D c hp s (orbit_good hw k 2)
      (Nat.cast_nonneg (α := ℝ) k) (show 0 ≤ (k:ℝ)*i by positivity)
    simpa only [measured,orbit,shift_shift,add_assoc,stride,Nat.cast_succ,mul_add,mul_one] using d
  · filter_upwards [visible_eventually D c hp k (orbit_good hw k 2)] with b h
    exact finite_segment D c p k (orbit_good hw k 2) b _ (front_visible h)

/-- The fourth moment costs twice the eventual gap rate in the exponent. -/
theorem rate_scale (C : WilsonFamily g) {k t : ℕ} (hk : 0 < k) (ht : 0 < t)
    (m : ℕ) :
    ((16:ℝ)^(t*horizon C k m))^4 ≤ Real.exp (2 * rate ((k:ℝ)/t) * (C.period m).val) := by
  have a : 0 < (k:ℝ) := by positivity
  have b : 0 < (t:ℝ) := by positivity
  have y : Real.log 16 ≤ 2*(2*rate k)*k := by
    rw [show (16:ℝ) = 2^(4:ℕ) by norm_num,Real.log_pow,rate]
    push_cast
    field_simp
    linarith
  have d := pow_le_pow_left₀ (by positivity)
    (scale_exp C k m (mul_pos (by norm_num) (rate_pos a)) y) t
  rw [← Real.exp_nat_mul] at d
  rw [mul_comm t _,pow_mul,← pow_mul, mul_comm t 4,pow_mul]
  apply d.trans_eq
  congr 1
  unfold rate
  field_simp

/-- At each box use the stronger of the two proved fourth-moment
bounds. The choice may depend on both indices. -/
def boxCost (C : WilsonFamily g) (N m : ℕ) : ℝ :=
  min (vacuumError C N m) (timeBend C N m ^ 2)

theorem boxCost_nonneg (c : WilsonTrajectory B C) (N m : ℕ) :
    0 ≤ boxCost C N m := le_min (vacuum_range c _ _).1 (sq_nonneg _)

theorem cost_bound (D : WilsonData B C) (c : WilsonTrajectory B C)
    (hp : StrictMono p) (s : Samples T p) {k : ℕ} (hk : 0 < k) {w : Raw C}
    (hw : w ∈ Future C) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ b in latticeLimit,
      measured D p (2*k) (orbit w (2*k) 2) b (horizon C (2*k) (p b.1)) ^ 4 ≤
        A * boxCost C b.2 (p b.1) := by
  obtain ⟨K,u,a⟩ := partition_weighted D c hp s (by positivity : 0 < 2*k) hw
  obtain ⟨J,v,e⟩ := bend_weighted D c hp s hk hw
  refine ⟨K+J,add_pos u v,?_⟩
  filter_upwards [a,e] with b r t
  rw [weighted,mul_pow,scaledError,mul_left_comm K] at r
  rw [weighted,mul_pow,scaledBend,mul_left_comm J] at t
  have q : 0 < ((16:ℝ)^horizon C (2*k) (p b.1))^4 := by positivity
  rw [boxCost,mul_min_of_nonneg _ _ (add_pos u v).le]
  exact le_min ((le_of_mul_le_mul_left r q).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right v.le) (vacuum_range c _ _).1))
    ((le_of_mul_le_mul_left t q).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left u.le) (sq_nonneg _)))

/-- A decay exponent 2R for the cost excludes energies below R.
The rational choice of grid affects the test positions only. -/
theorem gap_grid_cost (c : WilsonTrajectory B C) (r : FixedPointReturns C V)
    (hp : StrictMono p) (h : ContinuumLimit D V p T) {k t : ℕ}
    (hk : 0 < k) (ht : 0 < t) {R K : ℝ} (u : rate ((2*k:ℕ)/ (t:ℝ)) ≤ R)
    (e : ∃ᶠ b in latticeLimit, boxCost C b.2 (p b.1) ≤
      K * Real.exp (-(2*R) * (C.period (p b.1)).val)) :
    Disjoint (operatorEnergies T) (Ioo 0 (rate ((2*k:ℕ) / (t:ℝ)))) := by
  let m := 2*k
  have hm : 0 < m := by unfold m; positivity
  have s := samples r hp h
  have o := reflection_form D c hp s
  have j : 0 < (m:ℝ)/t := by positivity
  obtain ⟨P⟩ := h.vacuumSectors
  apply gap_of_phase_square h.reconstruction P j
  apply phase_from_grid h.reconstruction s h.phaseCorrelations o j
  apply sparse_grid s o j
  intro w hw
  obtain ⟨A,ha,a⟩ := cost_bound D c hp s hk hw
  apply sparse_from_rescaled D c hp s hm ht hw (A := A*K)
  apply (e.and_eventually a).mono
  rintro b ⟨d,f⟩
  have z : ((16:ℝ)^(t*horizon C m (p b.1)))^4 ≤
      Real.exp (2*R * (C.period (p b.1)).val) :=
    (rate_scale C hm ht _).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left u (by norm_num)) (by positivity)))
  rw [mul_pow]
  apply (mul_le_mul z (f.trans (mul_le_mul_of_nonneg_left d ha.le))
    (by positivity) (Real.exp_pos _).le).trans_eq
  rw [← mul_assoc A, mul_left_comm,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,mul_one]



/-- Taking the union over rational grid spacings gives the full open
interval, with no rounding of its upper endpoint. -/
theorem gap_cost (c : WilsonTrajectory B C) (r : FixedPointReturns C V)
    (hp : StrictMono p) (h : ContinuumLimit D V p T) {R K : ℝ}
    (e : ∃ᶠ b in latticeLimit, boxCost C b.2 (p b.1) ≤
      K * Real.exp (-(2*R) * (C.period (p b.1)).val)) :
    Disjoint (operatorEnergies T) (Ioo 0 R) := by
  apply Set.disjoint_left.mpr
  intro x hx v
  obtain ⟨k,t,hk,ht,b,u⟩ := between_rates v.1 v.2
  exact Set.disjoint_left.mp (gap_grid_cost c r hp h hk ht u.le e) hx ⟨v.1,b⟩

variable {G : {g : GaugeGroup // g.IsSimple}}

/-- A positive energy bounds how small the two finite tests can become
along the chosen refinement. This uses no gap hypothesis. -/
theorem energy_floor (M : NovemberModel G) {x : ℝ} (hx : x ∈ operatorEnergies M.hierarchy)
    (v : 0 < x) {R : ℝ} (u : x < R) (K : ℝ) :
    ∀ᶠ b in latticeLimit, K * Real.exp (-(2*R) * (M.run.family.period (M.indices b.1)).val) <
      boxCost M.run.family b.2 (M.indices b.1) := by
  obtain ⟨D,V,r,h⟩ := M.realizes.2
  by_contra! d
  exact Set.disjoint_left.mp
    (gap_cost M.realizes.1 r M.strict (h M.periods M.increasing) d) hx ⟨v,u⟩



/-- Uniform in the choice of late period, with the cutoff threshold
allowed to depend on the period. The exponent is finite because otherwise
a diagonal refinement would have no positive energy at all. -/
theorem cost_floor {B : Maxwell.Reference G.val} {run : Construction G.val}
    (r : run.Realizes B) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ m in atTop, ∀ᶠ N in atTop,
      Real.exp (-(2*R) * (run.family.period m).val) < boxCost run.family N m := by
  by_contra! d
  have a (i : ℕ) : ∃ᶠ m in atTop, ∃ᶠ N in atTop,
      boxCost run.family N m ≤ Real.exp (-(2*((i:ℝ)+1)) * (run.family.period m).val) :=
    d _ (by positivity)
  obtain ⟨p,hp,y⟩ := extraction_forall_of_frequently a
  let M : NovemberModel G := ⟨B,run,r,p,hp⟩
  let s := (run.refine p hp).indices
  obtain ⟨x,hx,u⟩ := M.spectrum_facts.2.2
  have q := eventually_curry_iff.mp (energy_floor M hx u (lt_add_one x) 1)
  have e : Tendsto (fun j => (s j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (run.refine p hp).increasing.tendsto_atTop
  obtain ⟨j,b,c⟩ := (q.and (e.eventually (eventually_ge_atTop x))).exists
  obtain ⟨N,z,w⟩ := ((y (s j)).and_eventually b).exists
  rw [one_mul] at w
  have i : -(2*((s j:ℝ)+1)) ≤ -(2*(x+1)) := by linarith only [c]
  exact w.not_ge (z.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right i (by positivity))))



section
open WilsonBootstrap Rectangle

/-- In a realizing construction every successful two-cube test has
a positive lower bound on its physical side. This conclusion does not
assume that a test succeeds, that a mass gap exists or that bare
couplings on different volumes are equal. -/
theorem cube_floor {B : Maxwell.Reference G.val} {run : Construction G.val}
    (r : run.Realizes B) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ m in atTop, ∀ᶠ N in atTop, ∀ n : ℕ+,
      CubeTest run.family.haar (run.family.beta N m) n →
        a * (run.family.denominator N).val < (n.val:ℝ) := by
  let C := run.family
  obtain ⟨R,rp,y⟩ := cost_floor (G := G) r
  refine ⟨min 1 (exponent/(8*R)),lt_min zero_lt_one (div_pos exponent_pos (by positivity)),?_⟩
  filter_upwards [y,C.periodStrict.tendsto_atTop.eventually (eventually_ge_atTop 2)] with m h p
  filter_upwards [h] with N d n t
  have := C.probability
  have := C.invariantHaar
  let q := halfSide (extent_eq r.1 N m)
  have a : 2*q.val = (C.period m).val * (C.denominator N).val := by
    rw [← PNat.mul_coe]
    exact congrArg PNat.val (halfSide_eq (extent_eq r.1 N m))
  apply lower_size rp p a
  intro j
  have v := d.trans_le (min_le_left _ _)
  rw [vacuumError,shortfall_axial (extent_eq r.1 N m)] at v
  exact v.trans_le ((transfer C.haar (C.beta N m)).exponential
    ((cubeTest_iff _ _ _).mp t) j timeAxis)

end



/-- The guaranteed gap is at least R if the combined cost has
exponent 2R on a volume sequence and its cutoff subsequences. -/
theorem matched_rate_select {run : Construction G.val} (w : MatchedRun run) {R K : ℝ}
    (e : ∃ᶠ m in atTop, ∃ᶠ N in atTop, boxCost run.family N m ≤
      K * Real.exp (-(2*R) * (run.family.period m).val)) :
    ∃ M : MatchedModel G, M.run = run ∧ Disjoint M.spectrum (Ioo 0 R) := by
  obtain ⟨p,hp,y⟩ := extraction_of_frequently_atTop e
  let M : MatchedModel G := ⟨run,w,p,hp⟩
  refine ⟨M,rfl,gap_cost w.trajectory w.fixedPeriodLimits M.model.strict
    M.refinement.continuum (K := K) ?_⟩
  apply (frequently_curry_iff _).mpr
  exact Eventually.frequently (Eventually.of_forall fun j => y ((run.refine p hp).indices j))

theorem matched_of_rate
    (source : ∀ g : GaugeGroup, g.IsSimple → ∃ run : Construction g, Nonempty (MatchedRun run) ∧
      ∃ R K : ℝ, 0 < R ∧ ∃ᶠ m in atTop, ∃ᶠ N in atTop,
        boxCost run.family N m ≤ K * Real.exp (-(2*R) * (run.family.period m).val)) :
    yangMillsGap := by
  apply matched_gap_iff.mpr
  intro G
  obtain ⟨run,⟨w⟩,R,K,h,d⟩ := source _ G.property
  obtain ⟨M,_,v⟩ := matched_rate_select (G := G) w d
  exact ⟨M,R,h,v⟩



end Reflected


end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Reflected.sparse_from_rescaled
#print axioms WilsonPublicCheck.Reflected.gap_cost
#print axioms WilsonPublicCheck.Reflected.energy_floor
#print axioms WilsonPublicCheck.Reflected.cost_floor
#print axioms WilsonPublicCheck.Reflected.cube_floor
#print axioms WilsonPublicCheck.Reflected.matched_rate_select
#print axioms WilsonPublicCheck.Reflected.matched_of_rate
