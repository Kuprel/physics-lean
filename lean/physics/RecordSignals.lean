import math.RecordRoutes
import math.RecordSignals
import physics.Axioms
import physics.ExperimentalConditions
import physics.SignalCalibration

namespace Theory
noncomputable section
open Set SignalAccess Causality Axioms ExperimentalConditions
open scoped NNReal

namespace RecordSignals
variable {F X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {D : Experiment F X E}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem agreement (same : A20 D.prob) (i j : F) (x y : X) :
    D.can i x y ↔ D.can j x y := by
  unfold Experiment.can
  rw [same i j]

omit [InnerProductSpace ℝ E] in
theorem speed_bound (forwardTime : A21 D.elapsed) (speedBound : A22 D.elapsed D.distance) :
    ∃ b : ℝ, 0 < b ∧ ∀ i l, (D.distance i l : ℝ) ≤ b * D.elapsed i l := by
  obtain ⟨b,hb,H⟩ := speedBound
  exact ⟨b,hb,fun i l => by simpa only [abs_of_nonneg (forwardTime i l)] using H i l⟩

omit [InnerProductSpace ℝ E] in
/-- With a bound and forward clocks, the positive-speed witness is
equivalent to having at least one nonstationary trip. -/
theorem moving_iff (forwardTime : A21 D.elapsed) (speedBound : A22 D.elapsed D.distance) :
    (∃ i l, 0 < (D.distance i l : ℝ)) ↔ ∃ s, 0 < s ∧ s ∈ D.speeds := by
  constructor
  · rintro ⟨i,l,hd⟩
    obtain ⟨b,hb,H⟩ := speed_bound forwardTime speedBound
    have ht := pos_of_mul_pos_right (hd.trans_le (H i l)) hb.le
    exact ⟨_,div_pos hd ht,i,l,ht,(div_mul_cancel₀ _ ht.ne').symm⟩
  · rintro ⟨s,hs,i,l,ht,eq⟩
    exact ⟨i,l,by rw [eq]; exact mul_pos hs ht⟩

end RecordSignals

open RecordSignals in
theorem ExperimentalConditions.TripReplay.moving {F X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Experiment F X E} (trials : TripReplay D) : ∃ i l, 0 < (D.distance i l : ℝ) := by
  obtain ⟨s,hs,i,l,ht,eq⟩ := trials.forward
  exact ⟨i,l,by rw [eq]; exact mul_pos hs ht⟩

namespace RecordSignals
variable {F X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {D : Experiment F X E}

/-- Only positive-duration records enter the supremum. -/
theorem attained (cap : A22 D.elapsed D.distance) (trials : TripReplay D) :
    0 < D.limit ∧ IsGreatest D.speeds D.limit := by
  obtain ⟨_,_,h⟩ := cap
  exact speed_attained (speeds_bounded h) trials.forward trials.closed

/-- Derive the sharp speed, including its attainment, from a possibly
non-sharp bound. Zero-duration links do not enter the supremum. -/
theorem maximum (forwardTime : A21 D.elapsed) (speedBound : A22 D.elapsed D.distance)
    (trials : TripReplay D) :
    0 < D.limit ∧ IsGreatest D.speeds D.limit ∧
      ∀ i l, (D.distance i l : ℝ) ≤ D.limit * D.elapsed i l := by
  obtain ⟨b,hb,H⟩ := speed_bound forwardTime speedBound
  obtain ⟨hc,top⟩ := attained speedBound trials
  have ratio (i) (l) (ht : 0 < D.elapsed i l) :
      (D.distance i l : ℝ) / D.elapsed i l ∈ D.speeds :=
    ⟨i,l,ht,(div_mul_cancel₀ _ ht.ne').symm⟩
  refine ⟨hc,top,?_⟩
  intro j k
  rcases (forwardTime j k).eq_or_lt with hz|hp
  · simpa only [← hz,mul_zero] using H j k
  · exact (div_le_iff₀ hp).mp (top.2 (ratio j k hp))

omit [InnerProductSpace ℝ E] in
/-- Each individual frame separates events. If their labels coincide,
a local handoff in both directions has zero duration in every frame. -/
theorem injective (locality : EventLocality D) (forwardTime : A21 D.elapsed)
    (speedBound : A22 D.elapsed D.distance) (i : F) : Function.Injective (D.chart i) := by
  intro x y eq
  let l : D.Link := ⟨(x,y),i,locality.handoff i x y eq⟩
  let r : D.Link := ⟨(y,x),i,locality.handoff i y x eq.symm⟩
  apply locality.separate
  intro j
  obtain ⟨b,_,H⟩ := speed_bound forwardTime speedBound
  have ht : (D.chart j y - D.chart j x).2 = 0 :=
    sub_eq_zero.mpr (le_antisymm (sub_nonneg.mp (forwardTime j r)) (sub_nonneg.mp (forwardTime j l)))
  have hd : ‖(D.chart j y - D.chart j x).1‖ ≤ b * (D.chart j y - D.chart j x).2 := H j l
  rw [ht,mul_zero] at hd
  exact (sub_eq_zero.mp (Prod.ext (norm_le_zero_iff.mp hd) ht : D.chart j y - D.chart j x = 0)).symm

/-- Replay a trip in any frame, including its origin. -/
theorem realize (trials : TripReplay D) {s : ℝ} (hs : s ∈ D.speeds)
    (i : F) {p q : E × ℝ} (h : Flash s p q) :
    ∃ x y, D.chart i x = p ∧ D.chart i y = q ∧ D.can i x y := by
  obtain ⟨j,l,ht,e⟩ := hs
  obtain ⟨t,hpos,v,hv,d⟩ := h
  obtain ⟨x,y,hx,hy,hxy⟩ := trials.replay j l ht v
    (by rw [show ‖v‖ = s from hv,e]) i p t hpos
  rw [hx,← d] at hy
  exact ⟨x,y,hx,(sub_left_inj.mp hy),hxy⟩

theorem surjective [Nontrivial E] (trials : TripReplay D) (i : F) :
    Function.Surjective (D.chart i) := by
  obtain ⟨v,hv,seen⟩ := trials.forward
  exact charts_onto hv (fun j _ _ h => realize trials seen j h) i

/-- A moving record supplies the spatial direction needed for two flashes. -/
theorem space (trials : TripReplay D) : Nontrivial E := by
  obtain ⟨i,l,h⟩ := trials.moving
  exact ⟨⟨(D.chart i l.val.2 - D.chart i l.val.1).1,0,norm_pos_iff.mp h⟩⟩

/-- Replay and the failed transfer replace both timing assumptions.
There is no prior sign assumption on the travel time of an arbitrary link. -/
theorem timing_of_gap (same : A20 D.prob) (records : EventLocality D)
    (trials : TripReplay D) (gap : Gap D) :
    A21 D.elapsed ∧ A22 D.elapsed D.distance := by
  letI : Nontrivial E := space trials
  have available (i : F) (l : D.Link) : D.can i l.val.1 l.val.2 := by
    obtain ⟨j,hj⟩ := l.property
    exact (agreement same j i _ _).mp hj
  obtain ⟨b,hb,bound⟩ := route_bound available records.handoff records.relay
    (fun _ hs i _ _ h => realize trials hs i h) trials.forward gap
  refine ⟨fun i l => (bound i l).1, b,hb,fun i l => ?_⟩
  rw [abs_of_nonneg (bound i l).1]
  exact (bound i l).2

/-- An absolute speed cap already rules out one recorded transfer. -/
theorem gap_of_cap (trials : TripReplay D) (cap : A22 D.elapsed D.distance) : Gap D := by
  letI : Nontrivial E := space trials
  obtain ⟨i,_,_⟩ := trials.moving
  obtain ⟨b,hb,h⟩ := cap
  exact ⟨i,gap_of_bound i (surjective trials i) hb (h i)⟩

/-- For experiment records, forward time is a consequence of frame
agreement, handoffs, relays, replay and an absolute speed cap. -/
theorem forward_of_cap (same : A20 D.prob) (records : EventLocality D) (trials : TripReplay D)
    (cap : A22 D.elapsed D.distance) : A21 D.elapsed :=
  (timing_of_gap same records trials (gap_of_cap trials cap)).1

theorem gap_iff_cap (same : A20 D.prob) (records : EventLocality D) (trials : TripReplay D) :
    Gap D ↔ A22 D.elapsed D.distance :=
  ⟨fun gap => (timing_of_gap same records trials gap).2, gap_of_cap trials⟩

theorem gap_iff (same : A20 D.prob) (records : EventLocality D) (trials : TripReplay D) :
    Gap D ↔ A21 D.elapsed ∧ A22 D.elapsed D.distance :=
  ⟨timing_of_gap same records trials, fun h => gap_of_cap trials h.2⟩

/-- Handoffs, direct fastest trips and just one relay exhaust exactly
the possible transfers. No positive-duration trip is faster than this. -/
theorem signal_access (records : EventLocality D)
    (forwardTime : A21 D.elapsed) (speedBound : A22 D.elapsed D.distance) (trials : TripReplay D) :
    0 < D.limit ∧ IsGreatest D.speeds D.limit ∧
    (∀ i, Function.Bijective (D.chart i)) ∧
    (∀ i, ∀ p q : E × ℝ, Flash D.limit p q →
      ∃ x y, D.chart i x = p ∧ D.chart i y = q ∧ D.can i x y) ∧
    ∀ i x y, D.can i x y ↔ ‖(D.chart i y - D.chart i x).1‖ ≤
      D.limit * (D.chart i y - D.chart i x).2 := by
  let _ : Nontrivial E := space trials
  obtain ⟨hc,hm,H⟩ := maximum forwardTime speedBound trials
  have bij (i) : Function.Bijective (D.chart i) :=
    ⟨injective records forwardTime speedBound i,surjective trials i⟩
  refine ⟨hc,hm,bij,fun i _ _ => realize trials hm.1 i,?_⟩
  intro i x y
  have direct {a b : X} (h : Flash D.limit (D.chart i a) (D.chart i b)) : D.can i a b := by
    obtain ⟨u,v,hu,hv,can⟩ := realize trials hm.1 i h
    rwa [← (bij i).1 hu,← (bij i).1 hv]
  constructor
  · intro h
    exact H i ⟨(x,y),i,h⟩
  · intro h
    rcases (SignalCalibration.cone hc).mpr h with eq|light|⟨⟨p,h₁,h₂⟩,_⟩
    · exact records.handoff i x y eq
    · exact direct light
    · obtain ⟨z,rfl⟩ := (bij i).2 p
      exact records.relay i x z y (direct h₁) (direct h₂)

theorem signal_access_of_gap (same : A20 D.prob) (records : EventLocality D)
    (gap : Gap D) (trials : TripReplay D) :
    0 < D.limit ∧ IsGreatest D.speeds D.limit ∧
    (∀ i, Function.Bijective (D.chart i)) ∧
    (∀ i, ∀ p q : E × ℝ, Flash D.limit p q →
      ∃ x y, D.chart i x = p ∧ D.chart i y = q ∧ D.can i x y) ∧
    ∀ i x y, D.can i x y ↔ ‖(D.chart i y - D.chart i x).1‖ ≤
      D.limit * (D.chart i y - D.chart i x).2 := by
  obtain ⟨forward,cap⟩ := timing_of_gap same records trials gap
  exact signal_access records forward cap trials

variable {c : ℝ} {p q a b : E × ℝ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem bit_agreement (same : A20 D.prob) : A20 D.relayBit := by
  intro i j z u
  have eq : D.can i = D.can j := funext fun x => funext fun y =>
    propext (agreement same i j x y)
  unfold Experiment.relayBit
  rw [eq]

variable (D) (same : A20 D.prob) (records : EventLocality D)
    (gap : Gap D) (trials : TripReplay D)
include same records gap trials

/-- The physical relay bit is calibrated by the same charts that turn
the order-defined front into the fastest trips. -/
theorem signal_relay :
    ∃ e : F → X ≃ E × ℝ, (∀ i x, e i x = D.chart i x) ∧
      (∀ i x y, Front (D.can i) x y ↔ Flash D.limit (e i x) (e i y)) ∧
      A20 D.relayBit ∧
      (∀ i x y, D.relayBit i (x,y) () = 1 ↔ Relay (Flash D.limit) (e i x) (e i y)) ∧
      Signals D.limit (changes e) (Flash D.limit) := by
  let _ : Nontrivial E := space trials
  obtain ⟨hc,_,bij,_,reach⟩ := signal_access_of_gap same records gap trials
  let e := fun i => Equiv.ofBijective (D.chart i) (bij i)
  have order (i) (x y) : D.can i x y ↔ Within D.limit (e i x) (e i y) := reach i x y
  have front (i) (x y) : Front (D.can i) x y ↔ Flash D.limit (e i x) (e i y) :=
    (transport_front (e i) (order i)).trans (front_iff hc)
  refine ⟨e,fun _ _ => rfl,front,bit_agreement same,?_,hc,Or.inr rfl,?_⟩
  · intro i x y
    refine Iff.trans ?_ (transport_relay (e i) (front i) (x := x) (y := y))
    simp [Experiment.relayBit]
  · have agree (i j) (x y) : Flash D.limit (e i x) (e i y) ↔ Flash D.limit (e j x) (e j y) := by
      rw [← front,← front]
      exact transport_front (Equiv.refl X) (agreement same i j)
    exact fun g hg p q => (generated e agree g hg p q).mp

/-- Every physical change of chart preserves and reflects strict causal
order. Measuring time in units of length gives the unit-speed relay test
on precisely the same event labels. -/
theorem inertial_frame_action :
    ∃ e : F → X ≃ E × ℝ, (∀ i x, e i x = D.chart i x) ∧
      CausalFrames.Causal D.limit (changes e) ∧
      (∀ g ∈ changes e, ∀ p q, BeforeC D.limit p q ↔ BeforeC D.limit (g p) (g q)) ∧
      A20 D.relayBit ∧
      ∃ u : F → X ≃ E × ℝ,
        (∀ i x, u i x = stretch D.limit (D.chart i x)) ∧
        (∀ i x y, D.relayBit i (x,y) () = 1 ↔ Relay (Flash 1) (u i x) (u i y)) ∧
        ∀ i j, CausalCone.CausalAuto ((u i).symm.trans (u j)) := by
  let _ : Nontrivial E := space trials
  obtain ⟨e,labels,_,rel,bit,h⟩ := signal_relay D same records gap trials
  let u := fun i => (e i).trans (stretchEquiv h.speed.ne')
  have test (i x y) : D.relayBit i (x,y) () = 1 ↔ Relay (Flash 1) (u i x) (u i y) := by
    rw [bit,relay_iff h.speed,relay_iff one_pos,beforeC_iff,beforeC_one]
    rfl
  refine ⟨e,labels,⟨h.speed,h.influence⟩,fun _ hg => h.order hg,rel,u,?_,test,?_⟩
  · intro i x
    exact congrArg (stretch D.limit) (labels i x)
  · intro i j
    -- Use frame i as the reference event labels of the unit-speed theorem.
    let z := fun k => (u i).symm.trans (u k)
    let prob := fun k (p : (E × ℝ) × (E × ℝ)) => D.relayBit k ((u i).symm p.1,(u i).symm p.2)
    have cmp : A20 prob := fun a b _ _ => rel a b _ _
    have order := SignalCalibration.frames z prob cmp (fun k _ _ => test k _ _) i j
    simpa [z] using order
end RecordSignals

namespace RecordSignals.Example

/- An explicit record network on a line. The frame labels translate both
origins, the sharp speed is one, and every speed in the interval occurs. -/

theorem model : A20 lab.prob ∧ EventLocality lab ∧ A21 lab.elapsed ∧
    A22 lab.elapsed lab.distance ∧ TripReplay lab ∧ lab.limit = 1 := by
  refine ⟨fun _ _ _ _ => rfl,⟨?_,?_,?_⟩,?_,⟨1,one_pos,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · exact fun x y h => add_right_cancel (h 0)
  · intro i x y eq
    have : x = y := add_right_cancel eq
    rw [possible,this]
    simp
  · intro i x y z h k
    rw [possible] at h k ⊢
    rw [show z-x = (z-y)+(y-x) by abel,Prod.fst_add,Prod.snd_add]
    exact (norm_add_le _ _).trans (add_le_add k h)
  · intro i l
    rw [(delta i l).2]
    exact (norm_nonneg _).trans (forward l)
  · intro i l
    rw [(delta i l).1,(delta i l).2,one_mul]
    exact (forward l).trans (le_abs_self _)
  · exact ⟨1,one_pos,by rw [velocities]; exact ⟨zero_le_one,le_rfl⟩⟩
  · change IsClosed lab.speeds
    rw [velocities]
    exact isClosed_Icc
  · intro i l ht v hv j p t hp
    have hs : ‖v‖ ∈ lab.speeds := ⟨i,l,ht,hv.symm⟩
    rw [velocities] at hs
    refine ⟨p-j,(p-j)+(t • v,t),sub_add_cancel _ _,?_,?_⟩
    · show (p-j+(t • v,t)+j)-(p-j+j) = _
      abel
    · rw [possible,add_sub_cancel_left]
      change ‖t • v‖ ≤ t
      rw [norm_smul,Real.norm_of_nonneg hp.le]
      exact mul_le_of_le_one_right hp.le hs.2
  · rw [Experiment.limit,velocities,csSup_Icc zero_le_one]
end RecordSignals.Example
end
end Theory
