import CheckSpatial
import math.WilsonPrediction

/-!
# Detecting a change of the energy increment from the two walls

Use an ordinary least-squares score under the Wilson probability. A trial
observable may depend on both walls and may be chosen separately in each
box. Reflection positivity identifies the exact best score, including the
mixed term between two different times.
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

namespace WallResponse
variable {g : GaugeGroup} {l : ℕ+} {T : ℕ}
variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)

/-- The two planes include only spatial links. -/
def OnWalls (T : ℕ) (a : C(Configuration g l,ℂ)) : Prop :=
  ∀ U V, EqOn U V (walls l T) → a U = a V

/-- The maximum is attained by a continuous function of the two planes.
The bound includes the mean and works for uncentered observations. -/
theorem best_score (e : l.val = 2*T) (f : C(Configuration g l,ℂ))
    (v : ∀ U V, EqOn U V (front l T ∪ walls l T) → f U = f V) :
    IsGreatest {s : ℝ | ∃ a, OnWalls T a ∧ score (wilsonLaw g l β ν) f a = s}
      (Spatial.innerAt ν β f f) := by
  let μ := productLaw l ν
  have : μ.IsMulRightInvariant := WilsonLocal.haar_right μ
  let D := density (action g l β)
  let p : ∀ U, 0 < D U := density_pos _
  let R := resample μ D p (front l T)
  have diff (a : C(Configuration g l,ℂ)) (w : OnWalls T a) :
      fitError μ p (front l T) f a =
        Spatial.innerAt ν β f f - score (wilsonLaw g l β ν) f a := by
    rw [Spatial.innerAt,mirror_variance ν β e f v,law_eq]
    exact fitError_eq μ p f (fun U V h => w U V (h.mono (outside l T)))
  constructor
  · let a : C(Configuration g l,ℂ) :=
      ⟨fun U => ⟨R (realPart f) U, R (imagPart f) U⟩,
        Complex.equivRealProdCLM.symm.continuous.comp
          ((R (realPart f)).continuous.prodMk (R (imagPart f)).continuous)⟩
    have w : OnWalls T a := by
      intro U V h
      apply Complex.ext
      · exact wall_projection μ D p (front_local e g β)
          (f := realPart f) (fun x y q => congrArg Complex.re (v x y q)) U V h
      · exact wall_projection μ D p (front_local e g β)
          (f := imagPart f) (fun x y q => congrArg Complex.im (v x y q)) U V h
    refine ⟨a,w,?_⟩
    have z : fitError μ p (front l T) f a = 0 := by
      change mean μ D ((R (realPart f) - R (realPart f)) * (R (realPart f) - R (realPart f))) +
        mean μ D ((R (imagPart f) - R (imagPart f)) * (R (imagPart f) - R (imagPart f))) = 0
      simp
    exact (sub_eq_zero.mp ((diff a w).symm.trans z)).symm
  · rintro _ ⟨a,w,rfl⟩
    exact sub_nonneg.mp ((diff a w) ▸ fitError_nonneg μ p (front l T) f a :
      0 ≤ Spatial.innerAt ν β f f - score (wilsonLaw g l β ν) f a)

variable {C : WilsonFamily g} {B : Maxwell.Reference g}
  (D : WilsonData B C) {w : Raw C} (hw : w ∈ Future C)
  (k : ℕ) (p : ℕ → ℕ) (b : ℕ × ℕ) (c : WilsonTrajectory B C)

open Spatial

include hw c in
theorem mixed_increment (i j : ℕ) (a : Visible C w k (p b.1) b.2)
    (h : i+j ≤ horizon C k (p b.1)) :
    let f := fun r => insertionDelta D b.2 (p b.1) k r w
    innerAt C.haar (C.beta b.2 (p b.1)) (f (i+2*j)) (f i) = measured D p k w b (i+j) := by
  have z := Spatial.move D hw b.2 (p b.1) k ⟨0,rfl⟩ (i+j) i j
  rw [displacedPair,displacedPair,zero_translate,zero_translate,
    show i+j+j = i+2*j by omega] at z
  exact z.trans (increment_norm D hw k p b c (i+j) a h)

/-- Trial functions use only the walls. The target is a time difference
with an arbitrary real coefficient and an arbitrary even displacement. -/
def scores (w : Raw C) (i j : ℕ) (q : ℝ) : Set ℝ :=
  let m := p b.1
  let N := b.2
  let f := fun r => insertionDelta D N m k r w
  let law := wilsonLaw g (C.period m * C.denominator N) (C.beta N m) C.haar
  {s | ∃ a, OnWalls (half C N m) a ∧ score law (f (i+2*j) - q • f i) a = s}

include hw c in
theorem scores_max (i j : ℕ) (q : ℝ) (a : Visible C w k (p b.1) b.2)
    (h : i+2*j ≤ horizon C k (p b.1)) :
    let v := measured D p k w b
    IsGreatest (scores D k p b w i j q) (v (i+2*j) - 2*q*v (i+j) + q^2*v i) := by
  have := C.probability
  have := C.invariantHaar
  let N := b.2
  let m := p b.1
  let l := C.period m * C.denominator N
  let f := fun r => insertionDelta D N m k r w
  let β := C.beta N m
  have : IsProbabilityMeasure (wilsonLaw g l β C.haar) := by
    rw [law_eq]
    exact tilt_prob _ _ (density_pos _)
  have vis (r : ℕ) (hr : r ≤ horizon C k (p b.1))
      (U V : Configuration g l) (e : EqOn U V (front l (half C N m))) : f r U = f r V :=
    congrArg₂ (· - ·) (front_visible a (r+1) (by omega) U V e)
      (front_visible a r (by omega) U V e)
  have d := best_score C.haar β (even_period c N m) (f (i+2*j) - q • f i) (by
    intro U V e
    have t := e.mono subset_union_left
    simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,vis _ h U V t,
      vis i (by omega) U V t])
  have z := mixed_increment D hw k p b c i j a (by omega)
  have u := increment_norm D hw k p b c (i+2*j) a h
  have v := increment_norm D hw k p b c i a (by omega)
  have t : innerAt C.haar β (f (i+2*j) - q • f i) (f (i+2*j) - q • f i) =
      measured D p k w b (i+2*j) - 2*q*measured D p k w b (i+j) +
        q^2*measured D p k w b i := by
    dsimp only [innerAt] at z u v ⊢
    rw [sub_left,sub_right,scale_left,sub_right,scale_right,scale_right,
      reflect_swap C.haar l β (f i) (f (i+2*j))]
    unfold f β N m
    rw [z,u,v]
    ring
  rw [t] at d
  exact d

end WallResponse

namespace MatchedModel
open Real WallResponse

variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

/-- Shift the measurement index only, leaving period and cutoff unchanged. -/
def laterBox (j : ℕ) (x : ℕ × ℕ × ℕ) := (x.1+j,x.2)

theorem laterBox_tendsto (j : ℕ) : Tendsto (laterBox j) lateBoxes lateBoxes := by
  intro s hs
  rw [Filter.mem_map]
  apply eventually_curry_iff.mpr
  exact (tendsto_add_atTop_nat j).eventually
    (eventually_curry_iff.mp (show ∀ᶠ x in lateBoxes, x ∈ s from hs))

theorem one_ratio_limit :
    Tendsto (fun x => M.signal (laterBox 1 x) / M.signal x)
      lateBoxes (𝓝 (exp (-2*M.energyRate))) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub M.normalized_loss
  rw [sub_sub_cancel] at h
  apply h.congr'
  filter_upwards [M.signal_pos] with x pos
  dsimp only [nearPart,farPart]
  rw [← sub_div,M.loss_balance]
  change 1 - (M.signal x - M.signal (laterBox 1 x)) / M.signal x = _
  rw [sub_div,div_self pos.ne',sub_sub_cancel]

/-- This is the ordered limit of finite-box ratios. The denominator
is eventually positive for every fixed shift. -/
theorem reading_ratio_limit (j : ℕ) :
    Tendsto (fun x => M.signal (laterBox j x) / M.signal x)
      lateBoxes (𝓝 (exp (-2*M.energyRate)^j)) := by
  induction j with
  | zero =>
    rw [pow_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [M.signal_pos] with x pos
    exact (div_self pos.ne').symm
  | succ j ih =>
    rw [pow_succ]
    apply (ih.mul (M.one_ratio_limit.comp (laterBox_tendsto j))).congr'
    filter_upwards [(laterBox_tendsto j).eventually M.signal_pos] with x pos
    dsimp only [Function.comp_apply]
    rw [div_mul_div_comm,mul_comm (M.signal (laterBox j x)),
      mul_div_mul_right _ _ pos.ne']
    rfl

def wallScores (j : ℕ) (q : ℝ) (x : ℕ × ℕ × ℕ) : Set ℝ :=
  scores M.data.lattice 1 M.data.periods x.2 M.probe x.1 j q

def responseValue (j : ℕ) (q : ℝ) (x : ℕ × ℕ × ℕ) :=
  M.signal (laterBox (2*j) x) - 2*q*M.signal (laterBox j x) + q^2*M.signal x

theorem response_maximum (j : ℕ) (q : ℝ) :
    ∀ᶠ x in lateBoxes, IsGreatest (M.wallScores j q x) (M.responseValue j q x) := by
  apply eventually_curry_iff.mpr
  apply Eventually.of_forall
  intro i
  filter_upwards [visible_eventually M.data.lattice M.data.trajectory M.data.increasing 1
    M.probe_future,M.room_limit.eventually (eventually_ge_atTop (i+2*j))] with b a h
  exact scores_max M.data.lattice M.probe_future 1 M.data.periods b M.data.trajectory i j q a h

/-- The exact normalized maximum, including the choice of coefficient
which makes every detector asymptotically ineffective. -/
theorem wall_response_limit (j : ℕ) (q : ℝ) :
    Tendsto (fun x => M.responseValue j q x / M.signal x) lateBoxes
      (𝓝 ((exp (-2*M.energyRate)^j - q)^2)) := by
  have h := ((M.reading_ratio_limit (2*j)).sub
    ((M.reading_ratio_limit j).const_mul (2*q))).add_const (q^2)
  rw [Nat.mul_comm 2 j,pow_mul,show (exp (-2*M.energyRate)^j)^2 -
    2*q*exp (-2*M.energyRate)^j + q^2 = (exp (-2*M.energyRate)^j - q)^2 by ring] at h
  apply h.congr'
  filter_upwards [M.signal_pos] with x pos
  dsimp only [responseValue]
  rw [add_div,sub_div,mul_div_cancel_right₀ _ pos.ne',mul_div_assoc, Nat.mul_comm 2 j]

theorem zero_score (j : ℕ) (q : ℝ) (x : ℕ × ℕ × ℕ) : 0 ∈ M.wallScores j q x := by
  refine ⟨0,fun _ _ _ => rfl,?_⟩
  simp [score,moment]

theorem signal_step_lt :
    ∀ᶠ x in lateBoxes, M.signal (laterBox 1 x) < exp (-2*M.energyRate) * M.signal x := by
  apply eventually_curry_iff.mpr
  apply Eventually.of_forall
  intro i
  filter_upwards [M.strict_net_loss i] with b a
  rw [M.loss_balance] at a
  change M.reading b (i+1) < exp (-2*M.energyRate) * M.reading b i
  linarith only [a]

theorem signal_shift_lt {j : ℕ} (hj : 0 < j) :
    ∀ᶠ x in lateBoxes, M.signal (laterBox j x) < exp (-2*M.energyRate)^j * M.signal x := by
  induction j, hj using Nat.le_induction with
  | base => simpa only [pow_one] using M.signal_step_lt
  | succ j _ ih =>
    filter_upwards [ih,(laterBox_tendsto j).eventually M.signal_step_lt] with x v w
    rw [pow_succ',mul_assoc]
    exact w.trans (mul_lt_mul_of_pos_left v (exp_pos _))

/-- One trial suffices per box, without any requirement that the trial
be optimal. A cofinal set of separations, periods and cutoffs suffices. -/
def WallChange (j : ℕ) (u : ℝ) : Prop :=
  ∃ᶠ x in lateBoxes, ∃ s ∈ M.wallScores j 1 x, u * M.signal x < s

theorem wall_change_le {j : ℕ} {u : ℝ} (h : M.WallChange j u) :
    u ≤ (exp (-2*M.energyRate)^j - 1)^2 := by
  apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds (M.wall_response_limit j 1)
  refine ((h.and_eventually M.signal_pos).and_eventually (M.response_maximum j 1)).mono ?_
  rintro x ⟨⟨⟨s,hs,b⟩,p⟩,a⟩
  exact (le_div_iff₀ p).mpr (b.le.trans (a.2 hs))

/-- Finite separations strictly beat the limiting threshold whenever
that threshold is positive. This preserves the endpoint in the test. -/
theorem wall_change_iff {j : ℕ} (hj : 0 < j) {u : ℝ} (hu : 0 < u) :
    M.WallChange j u ↔ u ≤ (exp (-2*M.energyRate)^j - 1)^2 := by
  refine ⟨M.wall_change_le,fun h => ?_⟩
  let r := exp (-2*M.energyRate)^j
  have l : r < 1 := by
    have a : r ≤ 1 := pow_le_one₀ (exp_pos _).le
      (exp_le_one_iff.mpr (by linarith only [M.energyRate_nonneg]))
    refine a.lt_of_ne ?_
    intro e
    change u ≤ (r-1)^2 at h
    rw [e,sub_self,zero_pow (by decide : 2 ≠ 0)] at h
    exact hu.not_ge h
  apply Eventually.frequently
  filter_upwards [M.signal_pos,M.signal_shift_lt hj,M.response_maximum j r,
    M.response_maximum j 1] with x p v z a
  refine ⟨_,a.1,lt_of_le_of_lt (mul_le_mul_of_nonneg_right h p.le) ?_⟩
  have t : 0 ≤ M.responseValue j r x := z.2 (M.zero_score j r x)
  have b := mul_pos (sub_pos.mpr l) (sub_pos.mpr v)
  change (r-1)^2 * M.signal x < _
  change 0 < (1-r)*(r*M.signal x - M.signal (laterBox j x)) at b
  unfold responseValue at t ⊢
  linarith only [t,b]

theorem wall_rate_iff {j : ℕ} (hj : 0 < j) {α : ℝ} (ha : 0 < α) :
    M.WallChange j ((exp (-2*α)^j - 1)^2) ↔ α ≤ M.energyRate := by
  have a : exp (-2*α)^j < 1 := pow_lt_one₀ (exp_pos _).le
    (exp_lt_one_iff.mpr (by linarith)) hj.ne'
  have b : exp (-2*M.energyRate)^j ≤ 1 := pow_le_one₀ (exp_pos _).le
    (exp_le_one_iff.mpr (by linarith only [M.energyRate_nonneg]))
  rw [M.wall_change_iff hj (sq_pos_of_ne_zero (sub_ne_zero.mpr a.ne)),
    sub_sq_comm _ 1, sub_sq_comm (exp (-2*M.energyRate)^j) 1,
    sq_le_sq₀ (sub_nonneg.mpr a.le) (sub_nonneg.mpr b),sub_le_sub_iff_left,
    pow_le_pow_iff_left₀ (exp_pos _).le (exp_pos _).le hj.ne',exp_le_exp]
  constructor <;> intro h <;> linarith

theorem gap_of_wall_change {j : ℕ} {u : ℝ} (hu : 0 < u) (h : M.WallChange j u) :
    ∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ) := by
  have p : 0 < M.energyRate := by
    refine M.energyRate_nonneg.lt_of_ne (fun z => ?_)
    have t := M.wall_change_le h
    simp [← z] at t
    exact hu.not_ge t
  exact ⟨_,by positivity,M.gap_of_energyRate p⟩

end MatchedModel

theorem matched_of_wall_change
    (h : ∀ G, ∃ M : MatchedModel G, ∃ j u, 0 < u ∧ M.WallChange j u) : MatchedGap := by
  apply matched_gap_iff.mpr
  intro G
  obtain ⟨M,_,_,p,t⟩ := h G
  exact ⟨M,M.gap_of_wall_change p t⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.WallResponse.best_score
#print axioms WilsonPublicCheck.WallResponse.scores_max
#print axioms WilsonPublicCheck.MatchedModel.response_maximum
#print axioms WilsonPublicCheck.MatchedModel.wall_response_limit
#print axioms WilsonPublicCheck.MatchedModel.wall_change_iff
#print axioms WilsonPublicCheck.MatchedModel.wall_rate_iff
#print axioms WilsonPublicCheck.matched_of_wall_change
