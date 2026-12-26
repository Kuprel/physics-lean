import math.WilsonAxialLaw
import math.WilsonCurrent
import math.WilsonLayer

/-!
# The axial law, cut between the times 0 and 1

`WilsonMidplane` cuts a periodic lattice of side 2H in the middle of the time links and writes
the Wilson law as a pairing of two independent halves X and Y. In the axial gauge this takes a
simple form: the slices 1, …, H are those of `axial X`, and the slices 0, -1, …, 1-H are the
slices 1, …, H of `axial Y`, in this order (`axial_seam`, `join_law`). The weight is a positive
definite kernel, so the axial law is reflection positive under t ↦ 1 - t, for all functions of
the spatial links (`Limit.fold_positive`). Gauge invariance is not needed.
-/

set_option autoImplicit false

namespace Theory.WilsonAxial
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonStrongCoupling Theory.WilsonCharge
open Theory.WilsonMidplane Theory.WilsonMirror
noncomputable section

/-! ## Opposite times -/

section
variable [Extra] {G : Type}

/-- The same link at the opposite time, t ↦ 1 - t. -/
def opp (e : Cell) : Cell := (Function.update e.1 0 (1 - e.1 0),e.2)

theorem opp_opp (e : Cell) : opp (opp e) = e := by
  refine Prod.ext (funext fun a => ?_) rfl
  by_cases h : a = 0
  · subst h; simp [opp]
  simp [opp]

theorem opp_time (e : Cell) : (opp e).1 0 = 1 - e.1 0 := by simp [opp]

/-- The configuration read at the opposite times. -/
def fold (z : Cell → G) : Cell → G := fun e => z (opp e)

theorem fold_fold (z : Cell → G) : fold (fold z) = z := funext fun e => congrArg z (opp_opp e)

/-- The first configuration at the times 1, 2, …, the second one at the opposite times. -/
def join (a b : Cell → G) : Cell → G := fun e => if 1 ≤ e.1 0 then a e else b (opp e)

theorem fold_join (a b : Cell → G) : fold (join a b) = join b a := by
  funext e
  have t := opp_time e
  simp only [fold,join,opp_opp]
  split_ifs <;> first | rfl | omega

theorem join_up (a b : Cell → G) {e : Cell} (h : 1 ≤ e.1 0) : join a b e = a e := ite_eq_left h

theorem join_down (a b : Cell → G) {e : Cell} (h : e.1 0 ≤ 0) : join a b e = b (opp e) :=
  ite_eq_right (by omega)

variable [TopologicalSpace G]

theorem fold_cont : Continuous (fold (G := G)) := continuous_pi fun _ => continuous_apply _

theorem join_cont : Continuous fun p : (Cell → G) × (Cell → G) => join p.1 p.2 := by
  refine continuous_pi fun e => ?_
  unfold join
  split_ifs
  · exact (continuous_apply e).comp continuous_fst
  exact (continuous_apply _).comp continuous_snd

end

/-! ## Heights on a torus -/

section
variable [Extra] {L : ℕ} [NeZero L] {H : ℕ}

theorem height_up {v : Axis → ℤ} (h0 : 0 ≤ v 0) (h1 : v 0 < L) :
    (height (wrapSite L v) : ℤ) = v 0 :=
  (ZMod.val_intCast (v 0)).trans (Int.emod_eq_of_lt h0 h1)

theorem height_down {v : Axis → ℤ} (h0 : v 0 < 0) (h1 : -(L:ℤ) ≤ v 0) :
    (height (wrapSite L v) : ℤ) = v 0 + L := by
  refine (ZMod.val_intCast (v 0)).trans ?_
  rw [← Int.add_emod_right]
  exact Int.emod_eq_of_lt (by omega) (by omega)

omit [NeZero L] in
theorem back_wrap (v : Axis → ℤ) :
    back (wrapSite L v) = wrapSite L (Function.update v 0 (-(v 0))) := by
  funext k
  by_cases h : k = 0
  · subst h
    simp [WilsonMirror.turn,wrapSite]
  simp [WilsonMirror.turn,wrapSite,h]

omit [NeZero L] in
theorem opp_wrap (v : Axis → ℤ) :
    back (wrapSite L v) + side L 0 = wrapSite L (Function.update v 0 (1 - v 0)) := by
  rw [back_wrap,← wrap_add]
  congr 1
  funext k
  by_cases h : k = 0
  · subst h
    simp [unit]
    ring
  simp [unit,h]

variable {G : Type} [Group G]

/-- The change of gauge which removes the time links of the second half at time 0. -/
def pull (y : Link L → G) (s : Site L) : G := if height s = 0 then y (s,0) else 1

/-- Two halves in one configuration. The gauge is chosen such that the axial configuration
splits. -/
def seam (H : ℕ) (x y : Link L → G) : Link L → G :=
  regaugeTorus (pull y) (glue H x (midway y))

omit [NeZero L] in
theorem seam_apply (x y : Link L → G) (v : Axis → ℤ) (i : Axis) :
    unroll L (seam H x y) (v,i) = pull y (wrapSite L v) * glue H x (midway y) (wrapSite L v,i) *
      (pull y (wrapSite L (v + unit i)))⁻¹ := by
  rw [wrap_add]
  rfl

theorem seam_time (hL : L = 2*H) (x y : Link L → G) {v : Axis → ℤ} (h0 : 0 ≤ v 0)
    (h1 : v 0 < H) : unroll L (seam H x y) (v,0) = unroll L x (v,0) := by
  have a := height_up (L := L) h0 (by omega)
  have b := height_up (L := L) (v := v + unit 0) (by simp [unit]; omega) (by simp [unit]; omega)
  have u : (v + unit 0) 0 = v 0 + 1 := by simp [unit]
  rw [u] at b
  rw [seam_apply,glue_time]
  change _ = x (wrapSite L v,0)
  rw [pull,pull,ite_eq_right (show ¬ height (wrapSite L (v + unit 0)) = 0 by omega)]
  by_cases z : v 0 = 0
  · have s0 : height (wrapSite L v) = 0 := by omega
    have f : back (wrapSite L v) = wrapSite L v := fixed_site hL _ (Or.inl s0) apart
    rw [ite_eq_left s0,ite_eq_left s0,midway_time,f]
    group
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
  group

theorem seam_space (hL : L = 2*H) (x y : Link L → G) {v : Axis → ℤ} {i : Axis} (hi : i ≠ 0)
    (h0 : 1 ≤ v 0) (h1 : v 0 ≤ H) : unroll L (seam H x y) (v,i) = unroll L x (v,i) := by
  have a := height_up (L := L) (v := v) (by omega) (by omega)
  have u := time_unit hi v
  have b := height_up (L := L) (v := v + unit i) (by omega) (by omega)
  have p : pull y (wrapSite L v) = 1 := ite_eq_right (by omega)
  have q : pull y (wrapSite L (v + unit i)) = 1 := ite_eq_right (by omega)
  rw [seam_apply,glue_space _ _ _ _ hi,p,q,ite_eq_left (by omega)]
  change _ = x (wrapSite L v,i)
  group

theorem seam_low (hL : L = 2*H) (hH : 1 ≤ H) (x y : Link L → G) {v : Axis → ℤ} {i : Axis}
    (hi : i ≠ 0) (h0 : 1 - (H:ℤ) ≤ v 0) (h1 : v 0 ≤ 0) : unroll L (seam H x y) (v,i) =
      pull y (wrapSite L v) * unroll L y (opp (v,i)) * (pull y (wrapSite L (v + unit i)))⁻¹ := by
  have a : ¬ (1 ≤ height (wrapSite L v) ∧ height (wrapSite L v) ≤ H) := by
    rcases h1.lt_or_eq with q | q
    · have := height_down (L := L) q (by omega)
      omega
    have := height_up (L := L) (v := v) (by omega) (by omega)
    omega
  rw [seam_apply,glue_space _ _ _ _ hi,ite_eq_right a,midway_space _ _ hi,opp_wrap]
  rfl

theorem seam_low_time (hL : L = 2*H) (x y : Link L → G) {v : Axis → ℤ}
    (h0 : 1 - (H:ℤ) ≤ v 0) (h1 : v 0 < 0) : unroll L (seam H x y) (v,0) =
      (unroll L y (Function.update v 0 (-(v 0)),0))⁻¹ *
        (pull y (wrapSite L (v + unit 0)))⁻¹ := by
  have a := height_down (L := L) h1 (by omega)
  rw [seam_apply,glue_time,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),midway_time,
    back_wrap,pull,ite_eq_right (by omega),one_mul]
  rfl

theorem line_low (hL : L = 2*H) (x y : Link L → G) (n : ℕ) : ∀ v : Axis → ℤ, v 0 = -(n:ℤ) →
    n < H → line (unroll L (seam H x y)) v * pull y (wrapSite L v) =
      line (unroll L y) (Function.update v 0 (1 - v 0)) := by
  induction n with
  | zero =>
    intro v hv hn
    have v0 : v 0 = 0 := by simpa using hv
    have a := height_up (L := L) (v := v) (by omega) (by omega)
    have e : Function.update v 0 (1 - v 0) = v + unit 0 := by
      funext k
      by_cases h : k = 0
      · subst h; simp [unit,v0]
      simp [unit,h]
    rw [e,line_step,line_zero _ v0,line_zero _ v0,pull,ite_eq_left (by omega)]
    rfl
  | succ n ih =>
    intro v hv hn
    push_cast at hv
    have u : (v + unit 0) 0 = -(n:ℤ) := by simp [unit]; omega
    have a := height_down (L := L) (v := v) (by omega) (by omega)
    have k := ih (v + unit 0) u (by omega)
    rw [line_step,seam_low_time hL x y (by omega) (by omega)] at k
    have e : Function.update (v + unit 0) 0 (1 - (v + unit 0) 0) =
        Function.update v 0 (-(v 0)) := by
      funext k
      by_cases h : k = 0
      · subst h; simp [unit]
      simp [unit,h]
    have e' : Function.update v 0 (1 - v 0) = Function.update v 0 (-(v 0)) + unit 0 := by
      funext k
      by_cases h : k = 0
      · subst h; simp [unit]; ring
      simp [unit,h]
    rw [e] at k
    rw [e',line_step,← k,pull,ite_eq_right (by omega)]
    group

/-- **The axial configuration of two halves.** -/
theorem axial_seam (hL : L = 2*H) (hH : 1 ≤ H) (x y : Link L → G) {e : Cell} (he : e.2 ≠ 0)
    (h0 : 1 - (H:ℤ) ≤ e.1 0) (h1 : e.1 0 ≤ H) : axial (unroll L (seam H x y)) e =
      join (axial (unroll L x)) (axial (unroll L y)) e := by
  obtain ⟨v,i⟩ := e
  change i ≠ 0 at he
  change 1 - (H:ℤ) ≤ v 0 at h0
  change v 0 ≤ H at h1
  rcases le_or_gt 1 (v 0) with q | q
  · rw [join_up _ _ q]
    refine axial_local (show 0 ≤ v 0 by omega) he (seam_space hL x y he q h1)
      fun t t0 t1 => ?_
    replace t1 : t < v 0 := t1
    refine ⟨seam_time hL x y (by simpa using t0) (by simp; omega),?_⟩
    have z : (Function.update v 0 t + unit i) 0 = t := by rw [time_unit he]; simp
    exact seam_time hL x y (by change 0 ≤ (Function.update v 0 t + unit i) 0; omega)
      (by change (Function.update v 0 t + unit i) 0 < _; omega)
  rw [join_down _ _ (show v 0 ≤ 0 by omega)]
  obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -(v 0) by omega)
  have a := line_low hL x y n v (by omega) (by omega)
  have b := line_low hL x y n (v + unit i) (by rw [time_unit he]; omega) (by omega)
  rw [time_unit he,update_unit he] at b
  rw [axial,axial,regauge_apply,regauge_apply]
  change line _ v * unroll L (seam H x y) (v,i) * (line _ (v + unit i))⁻¹ =
    line _ (Function.update v 0 (1 - v 0)) * _ *
      (line _ (Function.update v 0 (1 - v 0) + unit i))⁻¹
  rw [seam_low hL hH x y he h0 (by omega),← a,← b]
  group

omit [NeZero L] in
/-- The factor of a cut plaquette is a link of the slice 1. -/
theorem wing_axial (x : Link L → G) {e : Cell} (h0 : e.1 0 = 0) (h : e.2 ≠ 0) :
    wing H x (Theory.WilsonPair.wrapFace L (e.1,WilsonCurrent.plaq e)) =
      axial (unroll L x) (e.1 + unit 0,e.2) := by
  rw [WilsonCurrent.wing_far x h0 h,WilsonCurrent.far_apply,axial,regauge_apply,line_step,
    line_zero _ h0,add_right_comm,line_step,line_zero _ ((time_unit h e.1).trans h0)]
  simp

end

/-! ## The law of the two halves -/

section
variable [Extra] {L : ℕ} [NeZero L] {H : ℕ}
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] (R : Colour G N) (ν : Measure G) [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure]

/-- Multiplication of the time links at time 0. -/
def kickoff (k : Site L → G) (x : Link L → G) : Link L → G := fun e =>
  (if e.2 = 0 ∧ height e.1 = 0 then k e.1 else 1) * x e

omit [SecondCountableTopology G] [T2Space G] [IsProbabilityMeasure ν] in
theorem kickoff_prior (k : Site L → G) : MeasurePreserving (kickoff k)
    (Measure.pi fun _ : Link L => ν) (Measure.pi fun _ : Link L => ν) :=
  measurePreserving_pi _ _ fun e : Link L =>
    measurePreserving_mul_left ν (if e.2 = 0 ∧ height e.1 = 0 then k e.1 else 1)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem glue_kickoff (hL : L = 2*H) (k : Site L → G) (x y : Link L → G) :
    glue H (kickoff k x) (midway (kickoff k y)) = glue H x (midway y) := by
  have off (z : Link L → G) {e : Link L} (h : ¬ (e.2 = 0 ∧ height e.1 = 0)) :
      kickoff k z e = z e := by
    unfold kickoff
    rw [ite_eq_right h,one_mul]
  funext ⟨s,i⟩
  by_cases hi : i = 0
  · subst hi
    have hb := WilsonMidplane.height_back s
    rw [glue_time,glue_time,midway_time,midway_time]
    by_cases z : height s = 0
    · have f : back s = s := fixed_site hL s (Or.inl z) apart
      rw [ite_eq_left z,ite_eq_left z,f]
      simp only [kickoff,z,and_self,ite_true]
      group
    have hl := height_lt s
    rw [ite_eq_right z] at hb
    rw [off x (fun q => z q.2),off y (e := (back s,0)) (fun q => by
      have : height (back s) = 0 := q.2
      omega)]
  have m : midway (kickoff k y) (s,i) = midway y (s,i) := by
    rw [midway_space _ _ hi,midway_space _ _ hi,off y fun q => hi q.1]
  rw [glue_space _ _ _ _ hi,glue_space _ _ _ _ hi,m,off x fun q => hi q.1]

/-- **Two independent halves give the Haar measure.** -/
theorem seam_prior (hL : L = 2*H) :
    MeasurePreserving (fun p : (Link L → G) × (Link L → G) => seam H p.1 p.2)
      ((Measure.pi fun _ : Link L => ν).prod (Measure.pi fun _ : Link L => ν))
      (Measure.pi fun _ : Link L => ν) := by
  classical
  let X := Link L → G
  let μ : Measure X := Measure.pi fun _ => ν
  let κ : Measure (Site L → G) := Measure.pi fun _ => ν
  have : κ.IsMulRightInvariant := haar_right κ
  let g (p : X × X) : X := glue H p.1 (midway p.2)
  have hg : MeasurePreserving g (μ.prod μ) μ :=
    (glue_prior ν H).comp ((MeasurePreserving.id μ).prod (midway_prior ν))
  have cm := midway_cont (G := G) (L := L)
  have cg : Continuous g := by
    refine continuous_pi fun e => ?_
    have a : Continuous fun p : X × X => midway p.2 e := (continuous_apply e).comp
      (cm.comp continuous_snd)
    have b : Continuous fun p : X × X => p.1 e := (continuous_apply e).comp continuous_fst
    simp only [g,glue]
    split_ifs <;> first | exact a.mul b | exact b.mul a | exact b | exact a
  have cr : Continuous fun q : (Site L → G) × X => regaugeTorus q.1 q.2 := by
    refine continuous_pi fun e => ?_
    exact ((((continuous_apply e.1).comp continuous_fst).mul
      ((continuous_apply e).comp continuous_snd)).mul
        ((continuous_apply (e.1 + side L e.2)).comp continuous_fst).inv)
  let top (k : Site L → G) (s : Site L) : G := if height s = 0 then k s else 1
  have ct : Continuous top := by
    refine continuous_pi fun s => ?_
    simp only [top]
    split_ifs
    · exact continuous_apply s
    exact continuous_const
  have cp : Continuous (pull (G := G) (L := L)) := by
    refine continuous_pi fun s => ?_
    simp only [pull]
    split_ifs
    · exact continuous_apply _
    exact continuous_const
  have cs : Continuous fun p : X × X => seam H p.1 p.2 :=
    cr.comp ((cp.comp continuous_snd).prodMk cg)
  refine ⟨cs.measurable,ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  rw [integral_map cs.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  -- a change of the time links at time 0 on both sides only changes the gauge
  have move (k : Site L → G) : ∫ p, f (seam H p.1 p.2) ∂μ.prod μ =
      ∫ p : X × X, f (regaugeTorus (top k * pull p.2) (g p)) ∂μ.prod μ := by
    have q := (kickoff_prior (L := L) ν k).prod (kickoff_prior (L := L) ν k)
    have i := integral_map (μ := μ.prod μ) q.measurable.aemeasurable (f := fun p : X × X =>
      f (seam H p.1 p.2)) (f.continuous.comp cs).aestronglyMeasurable
    rw [q.map_eq] at i
    rw [i]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change f (seam H (kickoff k p.1) (kickoff k p.2)) = _
    unfold seam
    rw [glue_kickoff hL]
    congr 2
    funext s
    simp only [pull,kickoff,top,Pi.mul_apply]
    split_ifs <;> simp_all
  have fub {F : (Site L → G) × (X × X) → ℝ} (hF : Continuous F) :
      ∫ k, ∫ p, F (k,p) ∂μ.prod μ ∂κ = ∫ p, ∫ k, F (k,p) ∂κ ∂μ.prod μ :=
    integral_integral_swap (f := fun k p => F (k,p))
      (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have one : ∫ p, f (seam H p.1 p.2) ∂μ.prod μ =
      ∫ k, ∫ p : X × X, f (regaugeTorus (top k * pull p.2) (g p)) ∂μ.prod μ ∂κ := by
    simp only [← move,integral_const,probReal_univ,one_smul]
  have cf := f.continuous
  rw [show (∫ p : X × X, f (seam H p.1 p.2) ∂(Measure.pi fun _ : Link L => ν).prod
    (Measure.pi fun _ : Link L => ν)) = ∫ p, f (seam H p.1 p.2) ∂μ.prod μ from rfl,one,
    fub (F := fun q => f (regaugeTorus (top q.1 * pull q.2.2) (g q.2)))
      (cf.comp (cr.comp (((ct.comp continuous_fst).mul (cp.comp (continuous_snd.comp
        continuous_snd))).prodMk (cg.comp continuous_snd))))]
  have two (p : X × X) : ∫ k, f (regaugeTorus (top k * pull p.2) (g p)) ∂κ =
      ∫ k, f (regaugeTorus (top k) (g p)) ∂κ := by
    rw [← integral_mul_right_eq_self (μ := κ) (fun k => f (regaugeTorus (top k) (g p)))
      (pull p.2)]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    dsimp only
    congr 2
    funext s
    simp only [top,pull,Pi.mul_apply]
    split_ifs <;> simp
  simp only [two]
  rw [← fub (F := fun q => f (regaugeTorus (top q.1) (g q.2)))
    (cf.comp (cr.comp ((ct.comp continuous_fst).prodMk (cg.comp continuous_snd))))]
  have three (k : Site L → G) : ∫ p, f (regaugeTorus (top k) (g p)) ∂μ.prod μ = ∫ x, f x ∂μ := by
    have : ν.IsMulRightInvariant := haar_right ν
    have m : MeasurePreserving (regaugeTorus (top k)) μ μ :=
      measurePreserving_pi _ _ fun e : Link L =>
        (measurePreserving_mul_right ν (top k (e.1 + side L e.2))⁻¹).comp
          (measurePreserving_mul_left ν (top k e.1))
    have n := m.comp hg
    have i := integral_map (μ := μ.prod μ) n.measurable.aemeasurable (f := fun x => f x)
      cf.aestronglyMeasurable
    rw [n.map_eq] at i
    exact i.symm
  simp only [three,integral_const,probReal_univ,one_smul]
  rfl

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  in
theorem density_regauge (β : ℝ) (g : Site L → G) (x : Link L → G) :
    WilsonResampling.density (energy R β) (regaugeTorus g x) =
      WilsonResampling.density (energy R β) x := by
  refine congrArg (fun t : ℝ => Real.exp (-t)) (Finset.sum_congr rfl fun p _ => ?_)
  change β * (1 - R.trace (corner (regaugeTorus g x) p.1 p.2.val.1 p.2.val.2)) =
    β * (1 - R.trace (corner x p.1 p.2.val.1 p.2.val.2))
  rw [corner_regauge,R.invariant]

/-- The weight of two halves. -/
def halves (H : ℕ) (β : ℝ) (p : (Link L → G) × (Link L → G)) : ℝ :=
  Real.exp (-WilsonMidplane.cost R H β p.1) * Real.exp (-WilsonMidplane.cost R H β p.2) *
    R.kernel β (wing H p.1) (wing H p.2)

/-- **The axial law on a torus.** The slices 1, …, H come from one half, and the slices
0, …, 1-H come from the other half in the opposite order. -/
theorem join_law [Nonempty N] (hL : L = 2*H) (hH : 1 ≤ H) (β : ℝ) {S : Finset Cell}
    (hS : ∀ e ∈ S, e.2 ≠ 0 ∧ 1 - (H:ℤ) ≤ e.1 0 ∧ e.1 0 ≤ H) {Ψ : C(Cell → G,ℝ)}
    (u : Uses S Ψ) : ∫ x, Ψ (axial (unroll L x)) ∂law R ν L β =
      (∫ x, WilsonResampling.density (energy (L := L) R β) x ∂Measure.pi fun _ => ν)⁻¹ *
        ∫ p : (Link L → G) × (Link L → G), halves R H β p *
          Ψ (join (axial (unroll L p.1)) (axial (unroll L p.2)))
            ∂(Measure.pi fun _ => ν).prod (Measure.pi fun _ => ν) := by
  let μ : Measure (Link L → G) := Measure.pi fun _ => ν
  let d := WilsonResampling.density (energy (L := L) R β)
  have hd : ∀ x, 0 < d x := WilsonResampling.density_pos _
  have ca := axial_cont (G := G)
  have cu := unroll_cont (G := G) L
  let F : C(Link L → G,ℝ) := ⟨fun x => Ψ (axial (unroll L x)),by fun_prop⟩
  have a : ∫ x, F x ∂WilsonResampling.tilt μ d = WilsonResampling.mean μ d F :=
    WilsonResampling.integral_tilt μ d hd F
  have g := seam_prior (G := G) (L := L) (H := H) ν hL
  have i := integral_map (μ := μ.prod μ) g.measurable.aemeasurable
    (f := fun x => (d*F) x) (d*F).continuous.aestronglyMeasurable
  rw [g.map_eq] at i
  rw [law_eq]
  refine a.trans ?_
  change (∫ x, (d*F) x ∂μ) / (∫ x, d x ∂μ) = _
  rw [i,div_eq_inv_mul]
  refine congrArg _ (integral_congr_ae (Eventually.of_forall fun p => ?_))
  change d (seam H p.1 p.2) * Ψ (axial (unroll L (seam H p.1 p.2))) = _
  rw [u _ _ fun e he => axial_seam hL hH p.1 p.2 (hS e he).1 (hS e he).2.1 (hS e he).2.2]
  congr 1
  change WilsonResampling.density (energy R β) (regaugeTorus _ (glue H p.1 (midway p.2))) = _
  rw [density_regauge,glue_weight R hL]
  rfl

end

end
end Theory.WilsonAxial
