import CheckWallResponse
import CheckPlaneSteps

/-!
# A one-plane test for the Wilson energy rate

Compare the squared response of a detector to the distant energy
increment with the detector's own correlation at a fixed short lag.
The lag is in physical units. Both measurements use the original law.
A strictly positive margin relative to the detector norm must survive
at arbitrarily large separations. The detector itself can vary freely.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
noncomputable section
open YangMills
open Wilson Wilson.ObservablePhases Mirror Reflected Reflected.EuclideanData
open WilsonHankel WilsonPairing WilsonResampling
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
attribute [local instance] Mirror.periodic_prob

namespace WallLag

/-- Eliminate the trial's norm, lagged self-correlation and two overlaps.
V and W are the two energy readings and E is the squared residual.
There is no division by a trial norm. -/
theorem eliminate {V W E P Q c d r u t : ℝ} (v : 0 < V) (w : 0 ≤ W)
    (e : 0 ≤ E) (p : 0 ≤ P) (q : 0 ≤ Q) (hu : 0 < u) (ht : 0 < t)
    (first : c^2 ≤ P*V) (second : d^2 ≤ Q*W) (err : (d-r*c)^2 ≤ P*E)
    (test : V*(Q+u*P) < c^2) :
    t*u*r^2*V ≤ (1+t)*(t*u*(1-u)*W + E) := by
  have pos : 0 < c^2 := lt_of_le_of_lt (by positivity) test
  have sm : V*u*P ≤ c^2 := by linarith only [test,mul_nonneg v.le q]
  have lg : V*Q ≤ (1-u)*c^2 := by linarith only [test,mul_le_mul_of_nonneg_left first hu.le]
  have a : V*d^2 ≤ (1-u)*c^2*W := by
    linarith only [mul_le_mul_of_nonneg_left second v.le,mul_le_mul_of_nonneg_right lg w]
  have b : V*u*(d-r*c)^2 ≤ c^2*E := by
    linarith only [mul_le_mul_of_nonneg_left err (mul_pos v hu).le,
      mul_le_mul_of_nonneg_right sm e]
  have y : t*r^2*c^2 ≤ (1+t)*(t*d^2+(d-r*c)^2) := by
    linarith only [sq_nonneg (t*d+(d-r*c))]
  apply le_of_mul_le_mul_right _ pos
  have f := mul_le_mul_of_nonneg_left a (show 0 ≤ (1+t)*t*u by positivity)
  have g := mul_le_mul_of_nonneg_left b (show 0 ≤ 1+t by positivity)
  linarith only [f,g,mul_le_mul_of_nonneg_left y (mul_pos v hu).le]

variable {g : GaugeGroup} {l : ℕ+} {L : ℕ}
variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)

/-- The detector may extend into the positive half if it still fits
there after translation. In the one-plane application it lies at zero. -/
def Trial (L s : ℕ) (f a : C(Configuration g l,ℂ)) (u : ℝ) : Prop :=
  InSlab (2*L) a ∧ InSlab (2*L) (later s a) ∧
  rp ν β f f * (rp ν β (later s a) (later s a) + u * rp ν β a a) <
    (rp ν β a f)^2

theorem trial_bound (h : l.val = 4*L) {s : ℕ}
    {f f' f'' a : C(Configuration g l,ℂ)}
    (x : InSlab (2*L) f) (y : InSlab (2*L) f') (z : InSlab (2*L) f'')
    (m : rp ν β a f'' = rp ν β (later s a) f')
    (v : 0 < rp ν β f f) {u t : ℝ} (hu : 0 < u) (ht : 0 < t)
    (b : Trial ν β L s f a u) (r : ℝ) :
    t*u*r^2*rp ν β f f ≤ (1+t)*(t*u*(1-u)*rp ν β f' f' +
      rp ν β (f'' - r • f) (f'' - r • f)) := by
  obtain ⟨i,j,k⟩ := b
  have w : InSlab (2*L) (f'' - r • f) := z.sub (by
    intro U V d
    simp only [ContinuousMap.smul_apply,x U V d])
  have a' := rp_bound ν β h j y
  rw [← m] at a'
  refine eliminate v (rp_nonneg ν β h y) (rp_nonneg ν β h w)
    (rp_nonneg ν β h i) (rp_nonneg ν β h j) hu ht (rp_bound ν β h i x) a' ?_ k
  have z' := rp_bound ν β h i w
  unfold rp at *
  rw [sub_right,scale_right] at z'
  exact z'

/-- In the plane test all three terms involving the detector are ordinary
correlations. No conditional means or reflected observables are needed. -/
def Plane (s : ℕ) (f : C(Configuration g l,ℂ)) (V u : ℝ) : Prop :=
  ∃ a, InSlab 0 a ∧ V*(planeCross ν β a a (2*s) + u*planeCross ν β a a 0) <
    (planeCross ν β a f 0)^2

/-- A visible triple of increments, all in the same finite lattice. -/
structure Frame (L s : ℕ) (f y z : C(Configuration g l,ℂ)) (V W Z : ℝ) : Prop where
  side : l.val = 4*L
  room : s ≤ 2*L
  first : InSlab (2*L) f
  middle : InSlab (2*L) y
  last : InSlab (2*L) z
  shift : later s f = y
  move : ∀ a, rp ν β a z = rp ν β (later s a) y
  one : rp ν β f f = V
  two : rp ν β y y = W
  three : rp ν β z z = Z

namespace Frame
variable {ν β} {s : ℕ} {f y z : C(Configuration g l,ℂ)} {V W Z u t : ℝ}
  (d : Frame ν β L s f y z V W Z)

include d

theorem plane (b : Plane ν β s f V u) : ∃ a, Trial ν β L s f a u := by
  obtain ⟨a,w,h⟩ := b
  have k := quarter_pos d.side
  have dim := d.side
  have j := d.room
  have e (v : C(Configuration g l,ℂ)) : rp ν β a v = planeCross ν β a v 0 := by
    simpa only [Rectangle.later_zero,zero_add] using rp_later ν β dim w v 0 0
  refine ⟨a,w.mono (by omega),Rectangle.later_in (by omega) (by omega) w,?_⟩
  rw [d.one, rp_later ν β dim w,← two_mul,e,e]
  exact h

omit [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
theorem self (p : 0 < V) (w : W < (1-u)*V) : ∃ a, Trial ν β L s f a u := by
  refine ⟨f,d.first,d.shift.symm ▸ d.middle,?_⟩
  rw [d.shift,d.one,d.two,sq]
  exact mul_lt_mul_of_pos_left (by linarith only [w]) p

theorem bound (p : 0 < V) (hu : 0 < u) (ht : 0 < t)
    (b : ∃ a, Trial ν β L s f a u) (r : ℝ) :
    t*u*r^2*V ≤ (1+t)*(t*u*(1-u)*W + (Z - 2*r*W + r^2*V)) := by
  obtain ⟨a,b⟩ := b
  have mixed : rp ν β f z = W := by rw [d.move,d.shift,d.two]
  have res : rp ν β (z - r • f) (z - r • f) = Z - 2*r*W + r^2*V := by
    have first := d.one
    have last := d.three
    unfold rp at first last mixed ⊢
    rw [sub_left,sub_right,scale_left,sub_right,scale_right,scale_right,
      reflect_swap ν l β z f,mixed,first,last]
    ring
  have h := trial_bound ν β d.side d.first d.middle d.last (d.move a)
    (d.one.symm ▸ p) hu ht b r
  rwa [d.one,d.two,res] at h

end Frame

variable {C : WilsonFamily g} {B : Maxwell.Reference g}
  (D : WilsonData B C) {w : Raw C} (hw : w ∈ Future C)
  (p : ℕ → ℕ) (b : ℕ × ℕ) (c : WilsonTrajectory B C)

include hw c in
theorem frame (i j : ℕ) (a : Visible C w 1 (p b.1) b.2)
    (h : i+2*j ≤ horizon C 1 (p b.1)) (size : j ≤ quarter C (p b.1)) :
    have := C.probability
    let N := b.2
    let m := p b.1
    let f := fun r => insertionDelta D N m 1 r w
    let v := measured D p 1 w b
    Frame C.haar (C.beta N m) (extent C N m) (blocks C N j)
      (f i) (f (i+j)) (f (i+2*j)) (v i) (v (i+j)) (v (i+2*j)) := by
  have := C.probability
  have := C.invariantHaar
  let N := b.2
  let m := p b.1
  let f := fun r => insertionDelta D N m 1 r w
  have dim : 2*extent C N m = half C N m := by
    have y := extent_eq c N m
    have e := even_period c N m
    omega
  have vis (r : ℕ) (hr : r ≤ horizon C 1 (p b.1)) : InSlab (2*extent C N m) (f r) := by
    rw [dim]
    intro U V v
    have t := v.mono subset_union_left
    exact congrArg₂ (· - ·) (front_visible a (r+1) (by omega) U V t)
      (front_visible a r (by omega) U V t)
  have move (r : ℕ) : f (r+j) = later (blocks C N j) (f r) := by
    have t := delta_add D N m 1 r j hw
    rw [one_mul,delta_jump] at t
    exact t
  have d : blocks C N j ≤ extent C N m := Nat.mul_le_mul_left _ size
  refine ⟨extent_eq c N m, d.trans (show extent C N m ≤ 2*extent C N m by omega),
    vis i (by omega),vis _ (by omega),vis _ h,
    (move i).symm,?_,Spatial.increment_norm D hw 1 p b c i a (by omega),
    Spatial.increment_norm D hw 1 p b c (i+j) a (by omega),
    Spatial.increment_norm D hw 1 p b c _ a h⟩
  intro v
  change Spatial.innerAt C.haar (C.beta N m) v (f (i+2*j)) =
    Spatial.innerAt C.haar (C.beta N m) (later (blocks C N j) v) (f (i+j))
  have z := Spatial.transfer C.haar (C.beta N m) (C:=C) N m j v (f (i+j))
  rw [delta_jump] at z
  rw [show i+2*j = i+j+j by omega,move (i+j)]
  exact z.symm

end WallLag

namespace MatchedModel
open Real WallLag
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

def lagTrial (j : ℕ) (u : ℝ) (x : ℕ × ℕ × ℕ) : Prop :=
  let C := M.run.family
  let N := x.2.2
  let m := M.data.periods x.2.1
  let f := insertionDelta M.data.lattice N m 1 x.1 M.probe
  ∃ a, Trial C.haar (C.beta N m) (extent C N m) (blocks C N j) f a u

def planeTrial (j : ℕ) (u : ℝ) (x : ℕ × ℕ × ℕ) : Prop :=
  let C := M.run.family
  let N := x.2.2
  let m := M.data.periods x.2.1
  let f := insertionDelta M.data.lattice N m 1 x.1 M.probe
  WallLag.Plane C.haar (C.beta N m) (blocks C N j) f (M.signal x) u

theorem lag_frames (j : ℕ) :
    ∀ᶠ x in lateBoxes,
      let C := M.run.family
      let N := x.2.2
      let m := M.data.periods x.2.1
      let f := fun r => insertionDelta M.data.lattice N m 1 r M.probe
      Frame C.haar (C.beta N m) (extent C N m) (blocks C N j)
        (f x.1) (f (x.1+j)) (f (x.1+2*j)) (M.signal x)
        (M.signal (laterBox j x)) (M.signal (laterBox (2*j) x)) := by
  apply eventually_curry_iff.mpr
  apply Eventually.of_forall
  intro i
  filter_upwards [visible_eventually M.data.lattice M.data.trajectory M.data.increasing 1
    M.probe_future,M.room_limit.eventually (eventually_ge_atTop (i+2*j)),
    (quarter_large M.run.family M.data.increasing).eventually (eventually_ge_atTop j)]
      with b a h e
  exact frame M.data.lattice M.probe_future M.data.periods b M.data.trajectory i j a h e

/-- The estimate is uniform in the trial function, which may depend on
all three indices. The auxiliary parameter t will be sent to zero. -/
theorem lag_estimate {u t : ℝ} (hu : 0 < u) (ht : 0 < t) (j : ℕ) (r : ℝ) :
    ∀ᶠ x in lateBoxes, M.lagTrial j u x →
      t*u*r^2 ≤ (1+t)*(t*u*(1-u)*(M.signal (laterBox j x) / M.signal x) +
        M.responseValue j r x / M.signal x) := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  filter_upwards [M.signal_pos,M.lag_frames j] with x p d
  intro b
  rw [← mul_div_assoc, ← add_div, ← mul_div_assoc, le_div_iff₀ p]
  exact d.bound p hu ht b r

/-- A detector with excess u forces the j-step energy ratio below 1-u. -/
theorem lag_upper {u : ℝ} (hu : 0 < u) {j : ℕ} (h : ∃ᶠ x in lateBoxes, M.lagTrial j u x) :
    exp (-2*M.energyRate)^j ≤ 1-u := by
  let r := exp (-2*M.energyRate)^j
  have hr : 0 < r := pow_pos (exp_pos _) _
  by_contra! a
  let t := r - (1-u)
  have ht : 0 < t := sub_pos.mpr a
  have y := M.wall_response_limit j r
  change Tendsto _ lateBoxes (𝓝 ((r-r)^2)) at y
  rw [sub_self,zero_pow (by decide : 2 ≠ 0)] at y
  have l := (((M.reading_ratio_limit j).const_mul (t*u*(1-u))).add y).const_mul (1+t)
  have e : t*u*r^2 ≤ (1+t)*(t*u*(1-u)*r + 0) :=
    le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds l
      ((h.and_eventually (M.lag_estimate hu ht j r)).mono fun _ k => k.2 k.1)
  have f : r ≤ (1+t)*(1-u) := by
    apply le_of_mul_le_mul_left _ (show 0 < t*u*r by positivity)
    linarith only [e]
  have b : t = r-(1-u) := rfl
  linarith only [b,f,mul_pos ht hu]

/-- Allowing the whole forward half gives a sharp comparison, including
the endpoint. The particular trial for this direction is the increment. -/
theorem lag_iff {u : ℝ} (hu : 0 < u) {j : ℕ} (hj : 0 < j) :
    (∃ᶠ x in lateBoxes, M.lagTrial j u x) ↔ exp (-2*M.energyRate)^j ≤ 1-u := by
  refine ⟨M.lag_upper hu,fun h => Eventually.frequently ?_⟩
  filter_upwards [M.signal_pos,M.lag_frames j,M.signal_shift_lt hj] with x p d a
  exact d.self p (a.trans_le (mul_le_mul_of_nonneg_right h p.le))

/-- Restrict the detector to spatial links at time zero. This direction
does not require any estimate of the opposite wall. -/
theorem plane_lag_upper {u : ℝ} (hu : 0 < u) {j : ℕ}
    (h : ∃ᶠ x in lateBoxes, M.planeTrial j u x) :
    exp (-2*M.energyRate)^j ≤ 1-u := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  apply M.lag_upper hu
  exact (h.and_eventually (M.lag_frames j)).mono fun _ v => v.2.plane v.1

/-- The bound on the energy rate uses physical time j, independently of
the mesh and of the number of links supporting the plane detector. -/
theorem plane_rate {u : ℝ} (hu : 0 < u) {j : ℕ} (hj : 0 < j)
    (h : ∃ᶠ x in lateBoxes, M.planeTrial j u x) :
    0 < -log (1-u)/(2*j) ∧ -log (1-u)/(2*j) ≤ M.energyRate := by
  have k := M.plane_lag_upper hu h
  have p : 0 < exp (-2*M.energyRate)^j := pow_pos (exp_pos _) _
  have l := log_le_log p k
  rw [log_pow,log_exp] at l
  have a := log_neg (p.trans_le k) (by linarith : 1-u < 1)
  exact ⟨div_pos (neg_pos.mpr a) (by positivity),
    (div_le_iff₀ (by positivity : (0:ℝ) < 2*j)).mpr (by linarith only [l])⟩

theorem plane_gap {u : ℝ} (hu : 0 < u) {j : ℕ} (hj : 0 < j)
    (h : ∃ᶠ x in lateBoxes, M.planeTrial j u x) :
    let Δ := -log (1-u)/(2*j)/8000000
    0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ) := by
  obtain ⟨a,b⟩ := M.plane_rate hu hj h
  exact ⟨div_pos a (by norm_num),M.data.energy_gap a ((M.fast_iff a).mpr b)⟩

/-- In the absence of a gap the excess disappears uniformly over all
one-plane detectors, including choices made after seeing the two indices. -/
theorem no_gap_planes (n : ¬∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ))
    (j : ℕ) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ x in lateBoxes, ¬M.planeTrial j u x := by
  by_contra h
  have v : ∃ᶠ x in lateBoxes, M.planeTrial j u x := h
  have k := M.plane_lag_upper hu v
  rw [M.slow_iff.mp (M.slow_of_no_gap n),mul_zero,exp_zero,one_pow] at k
  linarith only [k,hu]

end MatchedModel

theorem matched_of_plane_lag
    (h : ∀ G, ∃ M : MatchedModel G, ∃ (j : ℕ) (u : ℝ), 0 < j ∧ 0 < u ∧
      ∃ᶠ x in MatchedModel.lateBoxes, M.planeTrial j u x) : MatchedGap := by
  apply matched_gap_iff.mpr
  intro G
  obtain ⟨M,_,_,a,b,t⟩ := h G
  exact ⟨M,_,M.plane_gap b a t⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.WallLag.trial_bound
#print axioms WilsonPublicCheck.MatchedModel.lag_iff
#print axioms WilsonPublicCheck.MatchedModel.plane_lag_upper
#print axioms WilsonPublicCheck.MatchedModel.no_gap_planes
#print axioms WilsonPublicCheck.MatchedModel.plane_gap
#print axioms WilsonPublicCheck.matched_of_plane_lag
