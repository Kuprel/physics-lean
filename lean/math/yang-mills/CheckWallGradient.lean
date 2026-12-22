import CheckWallArray
import CheckRegions
import CheckWidthRate

/-!
# Spatial differences of ordinary plane responses

A finite reflection-positive Bessel bound controls the squared change of
the entire detector profile by the spatial loss of the energy increment.
The detector cost only involves equal-time correlations.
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
variable {g : GaugeGroup} {l : ℕ+} {L : ℕ}
variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
variable (H : AddSubgroup (Site l))

theorem plane_zero (h : l.val = 4*L) {a : C(Configuration g l,ℂ)} (e : InSlab 0 a)
    (f : C(Configuration g l,ℂ)) :
    rp ν β a f = planeCross ν β a f 0 := by
  simpa only [Rectangle.later_zero,zero_add] using rp_later ν β h e f 0 0

theorem plane_bessel (h : l.val = 4*L) (d : ∀ z : H, z.val timeAxis = 0)
    {a f : C(Configuration g l,ℂ)} (e : InSlab 0 a) (v : InSlab (2*L) f) :
    responseSum ν β H a f ≤ rowAbs ν β H 0 a * rp ν β f f := by
  let A := fun i : H => translate a i
  let w := fun i : H => planeCross ν β (A i) f 0
  let S := ∑ i, (w i)^2
  let R := rowAbs ν β H 0 a
  change S ≤ R * rp ν β f f
  have p := rp_nonneg ν β h v
  by_cases b : 0 < S
  · have u : ∀ i, InSlab 0 (A i) := fun i => translate_plane e (d i)
    have row : ∀ i, ∑ j, |gram ν β 0 0 (A i) (A j)| ≤ R := by
      intro i
      apply (row_eq ν β H 0 0 a i).le.trans
      simp [rowCost,R,rowAbs,gram]
    have k := combine_plane w u
    have r := rp_bound ν β h (k.mono (Nat.zero_le _)) v
    have z : rp ν β (combine w A) f = S := by
      rw [plane_zero ν β h k,combine_left ν β h w u]
      simp only [S,w,sq]
    have q : rp ν β (combine w A) (combine w A) ≤ R*S := by
      rw [plane_zero ν β h k]
      simpa only [gram,mul_zero,zero_mul,add_zero] using gram_bound ν β h w u row
    rw [z,sq] at r
    apply le_of_mul_le_mul_right _ b
    exact (r.trans (mul_le_mul_of_nonneg_right q p)).trans_eq (by ring)
  · exact (le_of_not_gt b).trans (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) p)

def gradient (a f : C(Configuration g l,ℂ)) (z : Site l) :=
  ∑ i : H, (planeCross ν β (translate a (i.val-z)) f 0 -
    planeCross ν β (translate a i) f 0)^2

theorem gradient_eq (h : l.val = 4*L) (d : ∀ i : H, i.val timeAxis = 0)
    {a : C(Configuration g l,ℂ)} (e : InSlab 0 a) (f : C(Configuration g l,ℂ))
    (z : Site l) :
    gradient ν β H a f z = responseSum ν β H a (translate f z - f) := by
  refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
  have k := translate_plane e (d i)
  have j := cross_translate ν β a f (i.val-z) 0 0
  rw [show translate f 0 = f from Spatial.zero_translate f,
    show (0 : Site l) - (i.val-z) = z-i.val by abel] at j
  rw [← plane_zero ν β h k (translate f z - f),rp,sub_right]
  change _ = rp ν β (translate a i) (translate f z) - rp ν β (translate a i) f
  rw [plane_zero ν β h k,plane_zero ν β h k,cross_translate,j]

theorem gradient_bound (h : l.val = 4*L) (d : ∀ i : H, i.val timeAxis = 0)
    {a f : C(Configuration g l,ℂ)} (e : InSlab 0 a)
    (v : ∀ U V, EqOn U V (front l (2*L)) → f U = f V) (z : Spatial.Offset l) :
    gradient ν β H a f z.val ≤ rowAbs ν β H 0 a *
      (2*(Spatial.innerAt ν β f f - Spatial.innerAt ν β f (translate f z.val))) := by
  let y := translate f z.val
  have b : InSlab (2*L) (y-f) := by
    intro U V m
    exact congrArg₂ (· - ·) (v (shifted g z.val U) (shifted g z.val V)
      (fun _ j => m (Or.inl (Spatial.inside z j)))) (v _ _ (m.mono subset_union_left))
  have eq : rp ν β (y-f) (y-f) =
      2*(Spatial.innerAt ν β f f - Spatial.innerAt ν β f y) := by
    have p : Spatial.innerAt ν β y y = Spatial.innerAt ν β f f :=
      Spatial.translated_norm ν β z f
    unfold rp Spatial.innerAt at *
    rw [sub_left,sub_right,sub_right,p,reflect_swap ν l β y f]
    ring
  rw [gradient_eq ν β H h d e]
  exact (plane_bessel ν β H h d e b).trans_eq (congrArg (_ * ·) eq)

variable {C : WilsonFamily g} {B : Maxwell.Reference g} (D : WilsonData B C)
  {w : Raw C} (hw : w ∈ Future C) (p : ℕ → ℕ) (b : ℕ × ℕ) (c : WilsonTrajectory B C)

include hw c in
theorem gradient_box (n : ℕ) (vis : Visible C w 1 (p b.1) b.2)
    (r : n ≤ horizon C 1 (p b.1))
    (z : Spatial.Offset (C.period (p b.1) * C.denominator b.2))
    (H : AddSubgroup (Site (C.period (p b.1) * C.denominator b.2)))
    (d : ∀ i : H, i.val timeAxis = 0)
    {a : C(Configuration g (C.period (p b.1) * C.denominator b.2),ℂ)} (e : InSlab 0 a) :
    have := C.probability
    let β := C.beta b.2 (p b.1)
    gradient C.haar β H a (insertionDelta D b.2 (p b.1) 1 n w) z.val ≤
      rowAbs C.haar β H 0 a * (2*(measured D p 1 w b n -
        Spatial.displacedPair D b.2 (p b.1) 1 z w (2*n) 0)) := by
  have := C.probability
  have := C.invariantHaar
  have dim := extent_eq c b.2 (p b.1)
  have len := even_period c b.2 (p b.1)
  have k : 2*extent C b.2 (p b.1) = half C b.2 (p b.1) := by omega
  rw [two_mul n,Spatial.move D hw _ _ _ z n 0 n,zero_add,
    ← Spatial.increment_norm D hw 1 p b c n vis r]
  apply gradient_bound C.haar _ H dim d e
  rw [k]
  intro U V t
  exact congrArg₂ (· - ·) (front_visible vis (n+1) (by omega) U V t)
    (front_visible vis n (by omega) U V t)

end WallLag

namespace MatchedModel
open Real WallLag WilsonAxes WilsonLaplace WilsonInvariant
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

/-- Each of the six displacements uses the same source, spatial grid,
and detector. The displacement is rounded in the same way as the probe. -/
def sideGradient (b : ℕ × ℕ) (n : ℕ) (H : AddSubgroup (Site (M.boxSide b)))
    (a : C(Configuration G.val (M.boxSide b),ℂ)) (i : Axis) (s : ℝ) :=
  if e : i ∈ side timeAxis then
    WallLag.gradient M.run.family.haar (M.run.family.beta b.2 (M.data.periods b.1)) H a
      (insertionDelta M.data.lattice b.2 (M.data.periods b.1) 1 n M.probe)
      (M.offset b (s • axis i) (by simp [axis,(side_iff.mp e).symm])).val
  else 0

def gradientSum (b : ℕ × ℕ) (n : ℕ) (H : AddSubgroup (Site (M.boxSide b)))
    (a : C(Configuration G.val (M.boxSide b),ℂ)) (s : ℝ) :=
  ∑ i ∈ side timeAxis, (M.sideGradient b n H a i s + M.sideGradient b n H a i (-s))

def planeCost (b : ℕ × ℕ) (H : AddSubgroup (Site (M.boxSide b)))
    (a : C(Configuration G.val (M.boxSide b),ℂ)) :=
  rowAbs M.run.family.haar (M.run.family.beta b.2 (M.data.periods b.1)) H 0 a

theorem gradient_upper (n : ℕ) :
    ∀ᶠ b in latticeLimit, ∀ (H : AddSubgroup (Site (M.boxSide b))),
      (∀ i : H, i.val timeAxis = 0) → ∀ a, InSlab 0 a → ∀ s,
      M.gradientSum b n H a s ≤ M.planeCost b H a * (2*M.lossReading b n s) := by
  filter_upwards [visible_eventually M.data.lattice M.data.trajectory M.data.increasing 1
    M.probe_future,M.room_limit.eventually (eventually_ge_atTop n)] with b v r
  intro H d a e s
  unfold gradientSum lossReading
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have bound (t : ℝ) : M.sideGradient b n H a i t ≤
      M.planeCost b H a * (2*(M.reading b n - M.lateral b n i t)) := by
    rw [sideGradient,dif_pos hi,lateral,dif_pos hi]
    exact gradient_box M.data.lattice M.probe_future M.data.periods b M.data.trajectory
      n v r _ H d e
  rw [mul_add,mul_add]
  exact add_le_add (bound s) (bound (-s))

def gradientTrial (b : ℕ × ℕ) (n : ℕ) (s c : ℝ) : Prop :=
  ∃ H : AddSubgroup (Site (M.boxSide b)), (∀ i : H, i.val timeAxis = 0) ∧
    ∃ a, InSlab 0 a ∧ M.planeCost b H a * (c*s^2*M.reading b n) <
      stamp n * M.gradientSum b n H a s

/-- The physical displacement may depend on the time separation but is
held fixed during the continuum and infinite-volume limits. -/
def GradientTest (c : ℝ) :=
  ∃ᶠ n in atTop, ∃ s : ℝ, 0 < s ∧ ∃ᶠ b in latticeLimit, M.gradientTrial b n s c

theorem gradient_loss {n : ℕ} {s c : ℝ}
    (h : ∃ᶠ b in latticeLimit, M.gradientTrial b n s c) :
    c*s^2*M.level n ≤ 2*stamp n*M.spatialLoss n s := by
  apply le_of_tendsto_of_tendsto_of_frequently ((M.reading_limit n).const_mul (c*s^2))
    ((M.lossReading_limit n s).const_mul (2*stamp n))
  refine (h.and_eventually (M.gradient_upper n)).mono fun b t => ?_
  obtain ⟨⟨H,d,a,e,y⟩,z⟩ := t
  have v := y.trans_le (mul_le_mul_of_nonneg_left (z H d a e s) (stamp_pos n).le)
  rw [show stamp n * (M.planeCost b H a * (2*M.lossReading b n s)) =
    M.planeCost b H a * (2*stamp n*M.lossReading b n s) by ring] at v
  have p : 0 ≤ M.planeCost b H a := Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact (lt_of_mul_lt_mul_left v p).le

/-- Uniform in the physical displacement. There is no restriction on
its growth because only the upper transverse moment bound is needed. -/
theorem gradient_threshold {c : ℝ} (h : M.GradientTest c) :
    c ≤ 14*M.energyRate := by
  have t := M.coefficient_limit.const_mul 2
  rw [← mul_assoc,show (2:ℝ)*7 = 14 by norm_num] at t
  apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds t
  refine h.mono fun n u => ?_
  obtain ⟨s,q,r⟩ := u
  apply le_of_mul_le_mul_right _ (mul_pos (sq_pos_of_pos q) (M.level_pos n))
  rw [← mul_assoc c,mul_assoc (2:ℝ)]
  exact (M.gradient_loss r).trans (by
    rw [mul_assoc (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (M.loss_le_coefficient n q.le) (by norm_num))

theorem gradient_rate {c : ℝ} (h : M.GradientTest c) : c/14 ≤ M.energyRate := by
  linarith only [M.gradient_threshold h]

theorem gradient_gap {c : ℝ} (p : 0 < c) (h : M.GradientTest c) :
    let Δ := c/14/8000000
    0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ) := by
  have u : 0 < c/14 := by positivity
  exact ⟨div_pos u (by norm_num),M.data.energy_gap u ((M.fast_iff u).mpr (M.gradient_rate h))⟩

theorem no_gap_gradients (h : ¬∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ))
    {c : ℝ} (p : 0 < c) :
    ∀ᶠ n in atTop, ∀ s : ℝ, 0 < s → ∀ᶠ b in latticeLimit, ¬M.gradientTrial b n s c := by
  have e : ¬M.GradientTest c := fun j => h ⟨_,M.gradient_gap p j⟩
  unfold GradientTest at e
  push Not at e
  exact e

end MatchedModel

theorem matched_of_plane_gradients
    (h : ∀ G, ∃ M : MatchedModel G, ∃ c : ℝ, 0 < c ∧ M.GradientTest c) : MatchedGap := by
  apply matched_gap_iff.mpr
  intro G
  obtain ⟨M,_,a,b⟩ := h G
  exact ⟨M,_,M.gradient_gap a b⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.WallLag.plane_bessel
#print axioms WilsonPublicCheck.WallLag.gradient_bound
#print axioms WilsonPublicCheck.MatchedModel.gradient_upper
#print axioms WilsonPublicCheck.MatchedModel.gradient_threshold
#print axioms WilsonPublicCheck.MatchedModel.gradient_rate
#print axioms WilsonPublicCheck.MatchedModel.no_gap_gradients
#print axioms WilsonPublicCheck.matched_of_plane_gradients
