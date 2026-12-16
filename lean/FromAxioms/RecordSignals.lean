import FromAxioms.SignalCalibration
import FromAxioms.RodCalibration
import FromAxioms.CausalFrames

/-!
# From a record-transfer experiment to light signals and frame order

No chart is supplied as a bijection. The speed limit in A21 may be a
loose upper bound. Take the maximum of the measured speeds and use
replay to realize its entire boundary. Relays give the interior.
An order test then distinguishes the boundary from the interior without
requiring the observers to agree on a spatial direction or a clock.
-/

namespace FromAxioms
noncomputable section
open Set SignalAccess Causality SourceNode
open scoped NNReal

namespace RecordSignals

/-- The two endpoints name physical events. The probability refers to the
same experiment in every frame. A transfer is possible if it can succeed
with positive probability. -/
structure Experiment (F X E : Type*) where
  chart : F → X → E × ℝ
  success : F → X × X → Set.Icc (0 : ℝ) 1

namespace Experiment
variable {F X E : Type*} [NormedAddCommGroup E] (D : Experiment F X E)

def prob (i : F) (z : X × X) (_ : Unit) : ℝ := D.success i z
def can (i : F) (x y : X) : Prop := 0 < D.prob i (x,y) ()

/-- The same successful event pair supplies both elapsed time and distance.
A link seen in just one frame already counts in the bounds in every frame. -/
abbrev Link := {z : X × X // ∃ i, D.can i z.1 z.2}
def elapsed (i : F) (l : D.Link) := (D.chart i l.val.2 - D.chart i l.val.1).2
def distance (i : F) (l : D.Link) : ℝ≥0 :=
  ⟨‖(D.chart i l.val.2 - D.chart i l.val.1).1‖,norm_nonneg _⟩

def speeds : Set ℝ :=
  {s | ∃ (i : F) (l : D.Link), 0 < D.elapsed i l ∧
    (D.distance i l : ℝ) = s * D.elapsed i l}

def limit : ℝ := sSup D.speeds

end Experiment
end RecordSignals

namespace SourceNode
open RecordSignals
variable {F X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A19 for a shared record experiment. Distinct events can be told apart
somewhere. A local handoff and a relay of possible transfers are possible.
Frame independence of the probabilities is the general A19 predicate. -/
structure A19.records (D : Experiment F X E) : Prop where
  separate : ∀ x y, (∀ i, D.chart i x = D.chart i y) → x = y
  handoff : ∀ i x y, D.chart i x = D.chart i y → D.can i x y
  relay : ∀ i x y z, D.can i x y → D.can i y z → D.can i x z

/-- A21 for reproducible trips. One transfer moves a nonzero distance.
Attainable speeds are closed. A positive-duration trip can be replayed
at its measured speed in any direction, from any starting coordinates,
for any positive time. No candidate for a maximum is supplied. -/
structure A21.trials (D : Experiment F X E) : Prop where
  moving : ∃ i l, 0 < (D.distance i l : ℝ)
  closed : IsClosed D.speeds
  replay : ∀ i l, 0 < D.elapsed i l → ∀ (v : E),
    ‖v‖ * D.elapsed i l = (D.distance i l : ℝ) →
    ∀ (j : F) (p : E × ℝ) (t : ℝ), 0 < t →
      ∃ x y, D.chart j x = p ∧ D.chart j y - D.chart j x = (t • v,t) ∧ D.can j x y

end SourceNode

namespace RecordSignals
variable {F X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {D : Experiment F X E}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem agreement (same : A19 D.prob) (i j : F) (x y : X) :
    D.can i x y ↔ D.can j x y := by
  unfold Experiment.can
  rw [same i j]

omit [InnerProductSpace ℝ E] in
theorem speed_bound (a20 : A20 D.elapsed) (a21 : A21 D.elapsed D.distance) :
    ∃ b : ℝ, 0 < b ∧ ∀ i l, (D.distance i l : ℝ) ≤ b * D.elapsed i l := by
  obtain ⟨b,hb,H⟩ := a21
  exact ⟨b,hb,fun i l => by simpa only [abs_of_nonneg (a20 i l)] using H i l⟩

/-- Derive the sharp speed, including its attainment, from a possibly
non-sharp bound. Zero-duration links do not enter the supremum. -/
theorem maximum (a20 : A20 D.elapsed) (a21 : A21 D.elapsed D.distance)
    (trials : A21.trials D) :
    0 < D.limit ∧ IsGreatest D.speeds D.limit ∧
      ∀ i l, (D.distance i l : ℝ) ≤ D.limit * D.elapsed i l := by
  obtain ⟨b,hb,H⟩ := speed_bound a20 a21
  have bound : BddAbove D.speeds := by
    refine ⟨b,?_⟩
    rintro s ⟨i,l,ht,hs⟩
    exact le_of_mul_le_mul_right (hs ▸ H i l : s * D.elapsed i l ≤ b * D.elapsed i l) ht
  have ratio (i) (l) (ht : 0 < D.elapsed i l) :
      (D.distance i l : ℝ) / D.elapsed i l ∈ D.speeds :=
    ⟨i,l,ht,(div_mul_cancel₀ _ ht.ne').symm⟩
  obtain ⟨i,l,hd⟩ := trials.moving
  have ht := pos_of_mul_pos_right (hd.trans_le (H i l)) hb.le
  have max : IsGreatest D.speeds D.limit :=
    trials.closed.isGreatest_csSup ⟨_,ratio i l ht⟩ bound
  refine ⟨(div_pos hd ht).trans_le (max.2 (ratio i l ht)),max,?_⟩
  intro j k
  rcases (a20 j k).eq_or_lt with hz|hp
  · simpa only [← hz,mul_zero] using H j k
  · exact (div_le_iff₀ hp).mp (max.2 (ratio j k hp))

omit [InnerProductSpace ℝ E] in
/-- Each individual frame separates events. If their labels coincide,
a local handoff in both directions has zero duration in every frame. -/
theorem injective (locality : A19.records D) (a20 : A20 D.elapsed)
    (a21 : A21 D.elapsed D.distance) (i : F) : Function.Injective (D.chart i) := by
  intro x y eq
  let l : D.Link := ⟨(x,y),i,locality.handoff i x y eq⟩
  let r : D.Link := ⟨(y,x),i,locality.handoff i y x eq.symm⟩
  apply locality.separate
  intro j
  obtain ⟨b,_,H⟩ := speed_bound a20 a21
  have ht : (D.chart j y - D.chart j x).2 = 0 :=
    sub_eq_zero.mpr (le_antisymm (sub_nonneg.mp (a20 j r)) (sub_nonneg.mp (a20 j l)))
  have hd : ‖(D.chart j y - D.chart j x).1‖ ≤ b * (D.chart j y - D.chart j x).2 := H j l
  rw [ht,mul_zero] at hd
  exact (sub_eq_zero.mp (Prod.ext (norm_le_zero_iff.mp hd) ht : D.chart j y - D.chart j x = 0)).symm

/-- Replay a trip in any frame, including its origin. -/
theorem realize (trials : A21.trials D) {s : ℝ} (hs : s ∈ D.speeds)
    (i : F) {p q : E × ℝ} (h : Flash s p q) :
    ∃ x y, D.chart i x = p ∧ D.chart i y = q ∧ D.can i x y := by
  obtain ⟨j,l,ht,e⟩ := hs
  obtain ⟨t,hpos,v,hv,d⟩ := h
  obtain ⟨x,y,hx,hy,hxy⟩ := trials.replay j l ht v
    (by rw [show ‖v‖ = s from hv,e]) i p t hpos
  rw [hx,← d] at hy
  exact ⟨x,y,hx,(sub_left_inj.mp hy),hxy⟩

theorem surjective [Nontrivial E] (a20 : A20 D.elapsed) (a21 : A21 D.elapsed D.distance)
    (trials : A21.trials D) (i : F) : Function.Surjective (D.chart i) := by
  intro p
  obtain ⟨hc,hm,_⟩ := maximum a20 a21 trials
  obtain ⟨e,he,_⟩ := direction (0 : E)
  have flash : Flash D.limit p (p + (D.limit • e,1)) :=
    flash_iff.mpr (by rw [add_sub_cancel_left]; simp [norm_smul,he,abs_of_pos hc])
  obtain ⟨x,_,hx,_,_⟩ := realize trials hm.1 i flash
  exact ⟨x,hx⟩

/-- A moving record supplies the spatial direction needed for two flashes. -/
theorem space (trials : A21.trials D) : Nontrivial E := by
  obtain ⟨i,l,h⟩ := trials.moving
  exact ⟨⟨(D.chart i l.val.2 - D.chart i l.val.1).1,0,norm_pos_iff.mp h⟩⟩

/-- Handoffs, direct fastest trips and just one relay exhaust exactly
the possible transfers. No positive-duration trip is faster than this. -/
theorem signal_access (records : A19.records D)
    (a20 : A20 D.elapsed) (a21 : A21 D.elapsed D.distance) (trials : A21.trials D) :
    0 < D.limit ∧ IsGreatest D.speeds D.limit ∧
    (∀ i, Function.Bijective (D.chart i)) ∧
    (∀ i, ∀ p q : E × ℝ, Flash D.limit p q →
      ∃ x y, D.chart i x = p ∧ D.chart i y = q ∧ D.can i x y) ∧
    ∀ i x y, D.can i x y ↔ ‖(D.chart i y - D.chart i x).1‖ ≤
      D.limit * (D.chart i y - D.chart i x).2 := by
  let _ : Nontrivial E := space trials
  obtain ⟨hc,hm,H⟩ := maximum a20 a21 trials
  have bij (i) : Function.Bijective (D.chart i) :=
    ⟨injective records a20 a21 i,surjective a20 a21 trials i⟩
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

/-- Two intermediate events can both pass on the record, but neither one
can pass it to the other. This test uses only possible transfers. -/
def Fork {Y : Type*} (R : Y → Y → Prop) (p q : Y) : Prop :=
  ∃ a b, R p a ∧ R a q ∧ R p b ∧ R b q ∧ ¬ R a b ∧ ¬ R b a

/-- An irreducible direction of propagation. Intermediate events along the
same ray are allowed. The endpoints must be distinct. -/
def Front {Y : Type*} (R : Y → Y → Prop) (p q : Y) : Prop :=
  p ≠ q ∧ R p q ∧ ¬ Fork R p q

def Within (c : ℝ) (p q : E × ℝ) : Prop := ‖(q-p).1‖ ≤ c * (q-p).2

variable {c : ℝ} {p q a b : E × ℝ}

omit [InnerProductSpace ℝ E] in
private theorem simultaneous (h : Within c p q) (ht : p.2 = q.2) : p = q := by
  have e : (q-p).2 = 0 := sub_eq_zero.mpr ht.symm
  unfold Within at h
  rw [e,mul_zero] at h
  exact (sub_eq_zero.mp (Prod.ext (norm_le_zero_iff.mp h) e : q - p = 0)).symm

private theorem segment {x y : E} {u v : ℝ} (hx : ‖x‖ ≤ u) (hy : ‖y‖ ≤ v)
    (he : ‖x+y‖ = u+v) : ‖x+y‖ • x = u • (x+y) := by
  have tri := norm_add_le x y
  have ex : ‖x‖ = u := by linarith
  have ey : ‖y‖ = v := by linarith
  have col := norm_add_eq_iff_real.mp (show ‖x+y‖ = ‖x‖ + ‖y‖ by rw [ex,ey,he])
  rw [ex,ey] at col
  rw [he,add_smul,smul_add,col]

/-- The interval between lightlike endpoints is totally ordered. Equality
in the triangle inequality fixes each intermediate position from its time. -/
theorem comparable (hc : 0 < c) (eq : ‖(q-p).1‖ = c * (q-p).2)
    (ha : Within c p a) (ha' : Within c a q)
    (hb : Within c p b) (hb' : Within c b q) (ht : a.2 ≤ b.2) : Within c a b := by
  have time {x y : E × ℝ} (h : Within c x y) : x.2 ≤ y.2 :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h) hc)
  rcases (time ha).eq_or_lt with h|h
  · rwa [← simultaneous ha h]
  have hp : 0 < ‖(q-p).1‖ := eq.symm ▸ mul_pos hc (sub_pos.mpr (h.trans_le (time ha')))
  have pos (r : E × ℝ) (h₁ : Within c p r) (h₂ : Within c r q) :
      ‖(q-p).1‖ • (r-p).1 = (c * (r-p).2) • (q-p).1 := by
    have add : (r-p)+(q-r) = q-p := by abel
    rw [← add,Prod.fst_add]
    apply segment h₁ h₂
    rw [← Prod.fst_add,add,eq,← mul_add,← Prod.snd_add,add]
  have step : ‖(q-p).1‖ • (b-a).1 = (c * (b-a).2) • (q-p).1 := by
    rw [show b-a = (b-p)-(a-p) by abel,Prod.fst_sub (b-p) (a-p),smul_sub,pos b hb hb',pos a ha ha',
      ← sub_smul,Prod.snd_sub (b-p) (a-p),mul_sub c (b-p).2 (a-p).2]
  have hnonneg : 0 ≤ c * (b-a).2 := mul_nonneg hc.le (sub_nonneg.mpr ht)
  have he := congrArg norm step
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hp.le,Real.norm_of_nonneg hnonneg,mul_comm _ ‖(q-p).1‖] at he
  exact (mul_left_cancel₀ hp.ne' he).le

/-- Strict time order can be tested by the existence of a fork. In the
interior, choose two simultaneous intermediate positions, one at rest
and the other a small distance from it. -/
theorem fork_iff [Nontrivial E] (hc : 0 < c) :
    Fork (Within c) p q ↔ BeforeC c p q := by
  constructor
  · rintro ⟨a,b,ha,ha',hb,hb',hab,hba⟩
    have le : ‖(q-p).1‖ ≤ c * (q-p).2 := by
      rw [show q-p = (a-p)+(q-a) by abel,Prod.fst_add,Prod.snd_add,mul_add]
      exact (norm_add_le _ _).trans (add_le_add ha ha')
    apply lt_of_le_of_ne le
    intro eq
    rcases le_total a.2 b.2 with h|h
    · exact hab (comparable hc eq ha ha' hb hb' h)
    · exact hba (comparable hc eq hb hb' ha ha' h)
  · intro h
    unfold BeforeC at h
    let t := (c * (q-p).2 - ‖(q-p).1‖) / (2*c)
    have ht : 0 < t := div_pos (sub_pos.mpr h) (by positivity)
    have spare : c*t + c*t = c * (q-p).2 - ‖(q-p).1‖ := by
      unfold t
      field_simp
      ring
    obtain ⟨e,he,_⟩ := direction (0 : E)
    let w := (c*t) • e
    have hw : ‖w‖ = c*t := by simp [w,norm_smul,he,abs_of_pos hc,abs_of_pos ht]
    have mid (v : E) (hv : ‖v‖ ≤ c*t) :
        Within c p (p+(v,t)) ∧ Within c (p+(v,t)) q := by
      constructor
      · unfold Within
        rwa [add_sub_cancel_left]
      · unfold Within
        rw [← sub_sub,Prod.fst_sub,Prod.snd_sub,mul_sub]
        exact (norm_sub_le _ _).trans (by change ‖(q-p).1‖ + ‖v‖ ≤ c * (q-p).2 - c*t; linarith)
    obtain ⟨ha,ha'⟩ := mid 0 (by rw [norm_zero]; exact (mul_pos hc ht).le)
    obtain ⟨hb,hb'⟩ := mid w hw.le
    have ne : p+((0:E),t) ≠ p+(w,t) := by
      intro eq
      have z : (0:E) = w := congrArg Prod.fst (add_left_cancel eq)
      exact (norm_pos_iff.mp (hw.symm ▸ mul_pos hc ht)) z.symm
    exact ⟨_,_,ha,ha',hb,hb',fun h => ne (simultaneous h rfl),
      fun h => ne (simultaneous h rfl).symm⟩

theorem front_iff [Nontrivial E] (hc : 0 < c) :
    Front (Within c) p q ↔ Flash c p q := by
  rw [Front,fork_iff hc,Within,BeforeC,flash_iff,not_lt]
  constructor
  · rintro ⟨ne,le,ge⟩
    have pos : 0 ≤ (q-p).2 := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans le) hc
    exact ⟨pos.lt_of_ne fun e => ne (simultaneous (c := c) le (sub_eq_zero.mp e.symm).symm),
      le.antisymm ge⟩
  · rintro ⟨ht,e⟩
    exact ⟨fun eq => ht.ne' (by rw [eq,sub_self]; rfl),e.le,e.ge⟩

/-- A two-leg trip without a direct one, on abstract event labels. -/
def Via {Y : Type*} (R : Y → Y → Prop) (x y : Y) : Prop :=
  (∃ a, R x a ∧ R a y) ∧ ¬ R x y

section Transport
variable {Y Z : Type*} {R : Y → Y → Prop} {T : Z → Z → Prop}
  {x y : Y} (e : Y ≃ Z) (h : ∀ a b, R a b ↔ T (e a) (e b))

include h in
theorem transport_fork : Fork R x y ↔ Fork T (e x) (e y) := by
  constructor
  · rintro ⟨a,b,ha,ha',hb,hb',hab,hba⟩
    exact ⟨e a,e b,(h _ _).mp ha,(h _ _).mp ha',(h _ _).mp hb,(h _ _).mp hb',
      mt (h a b).mpr hab,mt (h b a).mpr hba⟩
  · rintro ⟨u,v,ha,ha',hb,hb',hab,hba⟩
    obtain ⟨a,rfl⟩ := e.surjective u
    obtain ⟨b,rfl⟩ := e.surjective v
    exact ⟨a,b,(h _ _).mpr ha,(h _ _).mpr ha',(h _ _).mpr hb,(h _ _).mpr hb',
      mt (h a b).mp hab,mt (h b a).mp hba⟩

include h in
theorem transport_front : Front R x y ↔ Front T (e x) (e y) := by
  rw [Front,Front,transport_fork e h,h x y,ne_eq,ne_eq,e.injective.eq_iff]

include h in
theorem transport_relay : Via R x y ↔ Via T (e x) (e y) := by
  unfold Via
  refine and_congr ?_ (not_congr (h x y))
  constructor
  · rintro ⟨a,hx,hy⟩
    exact ⟨e a,(h _ _).mp hx,(h _ _).mp hy⟩
  · rintro ⟨v,hx,hy⟩
    obtain ⟨a,rfl⟩ := e.surjective v
    exact ⟨a,(h _ _).mpr hx,(h _ _).mpr hy⟩

end Transport

open scoped Classical in
/-- A binary indication of feasibility, computed from the support of the
transfer probabilities. It does not claim certainty on any one trial. -/
def Experiment.relayBit (D : Experiment F X E) (i : F) (z : X × X) (_ : Unit) : ℝ :=
  if Via (Front (D.can i)) z.1 z.2 then 1 else 0

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem bit_agreement (same : A19 D.prob) : A19 D.relayBit := by
  intro i j z u
  have eq : D.can i = D.can j := funext fun x => funext fun y =>
    propext (agreement same i j x y)
  unfold Experiment.relayBit
  rw [eq]

/-- Coordinate changes, their inverses and their finite compositions.
We do not assume that a particular boost is present. -/
def changes (e : F → X ≃ E × ℝ) : Subgroup (Equiv.Perm (E × ℝ)) :=
  Subgroup.closure (Set.range fun ij : F × F => (e ij.1).symm.trans (e ij.2))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem change_mem (e : F → X ≃ E × ℝ) (i j : F) :
    (e i).symm.trans (e j) ∈ changes e :=
  Subgroup.subset_closure ⟨(i,j),rfl⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem generated (e : F → X ≃ E × ℝ) {R : E × ℝ → E × ℝ → Prop}
    (agree : ∀ i j x y, R (e i x) (e i y) ↔ R (e j x) (e j y))
    (g : Equiv.Perm (E × ℝ)) (hg : g ∈ changes e) :
    ∀ p q, R p q ↔ R (g p) (g q) := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨⟨i,j⟩,rfl⟩ := hg
    intro p q
    simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using
      agree i j ((e i).symm p) ((e i).symm q)
  | one => exact fun _ _ => Iff.rfl
  | mul g k _ _ ihg ihk => exact fun p q => (ihk p q).trans (ihg _ _)
  | inv g _ ih =>
    intro p q
    simpa using (ih (g⁻¹ p) (g⁻¹ q)).symm

variable (D) (same : A19 D.prob) (records : A19.records D)
    (a20 : A20 D.elapsed) (a21 : A21 D.elapsed D.distance) (trials : A21.trials D)
include same records a20 a21 trials

/-- The physical relay bit is calibrated by the same charts that turn
the order-defined front into the fastest trips. -/
theorem signal_relay :
    ∃ e : F → X ≃ E × ℝ, (∀ i x, e i x = D.chart i x) ∧
      (∀ i x y, Front (D.can i) x y ↔ Flash D.limit (e i x) (e i y)) ∧
      A19 D.relayBit ∧
      (∀ i x y, D.relayBit i (x,y) () = 1 ↔ Relay (Flash D.limit) (e i x) (e i y)) ∧
      Signals D.limit (changes e) (Flash D.limit) := by
  let _ : Nontrivial E := space trials
  obtain ⟨hc,_,bij,_,reach⟩ := signal_access records a20 a21 trials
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
      A19 D.relayBit ∧
      ∃ u : F → X ≃ E × ℝ,
        (∀ i x, u i x = stretch D.limit (D.chart i x)) ∧
        (∀ i x y, D.relayBit i (x,y) () = 1 ↔ Relay (Flash 1) (u i x) (u i y)) ∧
        ∀ i j, CausalCone.CausalAuto ((u i).symm.trans (u j)) := by
  let _ : Nontrivial E := space trials
  obtain ⟨e,labels,_,rel,bit,h⟩ := signal_relay D same records a20 a21 trials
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
    have cmp : A19 prob := fun a b _ _ => rel a b _ _
    have order := SignalCalibration.frames z prob cmp (fun k _ _ => test k _ _) i j
    simpa [z] using order

omit same records a20 a21 trials in
/-- The earlier one-axis clock condition is a consequence of preserving
timelike order. It requires no assumption about frame velocities. -/
theorem clock_signals {s : ℝ} {G : Subgroup (Equiv.Perm (ℝ × ℝ))}
    (h : CausalFrames.Causal s G) {g : Equiv.Perm (ℝ × ℝ)} (hg : g ∈ G) :
    SignalFrames.ClockSignals s (fun x => ![(g (x 0,x 1)).1, (g (x 0,x 1)).2]) := by
  intro t ht
  have before : BeforeC s ((0:ℝ),0) (0,t) := by
    simpa [BeforeC] using mul_pos h.speed ht
  have out := h.influence g hg _ _ before
  have lt : |(g (0,t)).1 - (g (0,0)).1| < s * ((g (0,t)).2 - (g (0,0)).2) := by
    simpa [BeforeC,Real.norm_eq_abs] using out
  exact ⟨pos_of_mul_pos_right ((abs_nonneg _).trans_lt lt) h.speed.le,lt.le⟩

omit same records a20 a21 trials in
/-- The causal conclusion leaves an overall scale free. The existing
reciprocal clock hypothesis fixes it in the dimension range of Zeeman's
theorem. This last calibration is not a consequence of record access. -/
theorem calibrated [FiniteDimensional ℝ E] (hE : 2 ≤ Module.finrank ℝ E)
    {G : Subgroup (Equiv.Perm (E × ℝ))} (h : CausalFrames.Causal c G)
    (clocks : ∀ g ∈ G, CausalCone.rate g = CausalCone.rate ⇑g⁻¹)
    {g : Equiv.Perm (E × ℝ)} (hg : g ∈ G) :
    ∃ L : (E × ℝ) →L[ℝ] (E × ℝ), (∀ v w, minkC c (L v) (L w) = minkC c v w) ∧
      0 < (L ((0 : E), (1 : ℝ))).2 ∧ ∀ p, g p = g 0 + L p :=
  poincare_of_relativity hE ⟨h.speed,h.influence,clocks⟩ hg

end RecordSignals

namespace RecordSignals.Example

/- An explicit record network on a line. The frame labels translate both
origins, the sharp speed is one, and every speed in the interval occurs. -/
abbrev Point := ℝ × ℝ

def lab : Experiment Point Point ℝ where
  chart i x := x+i
  success _ z := if ‖(z.2 - z.1).1‖ ≤ (z.2 - z.1).2 then ⟨1,by simp⟩ else ⟨0,by simp⟩

theorem possible (i x y : Point) :
    lab.can i x y ↔ ‖(y-x).1‖ ≤ (y-x).2 := by
  simp only [Experiment.can,Experiment.prob,lab]
  split <;> simp_all

theorem delta (i : Point) (l : lab.Link) :
    (lab.distance i l : ℝ) = ‖(l.val.2-l.val.1).1‖ ∧
    lab.elapsed i l = (l.val.2-l.val.1).2 := by
  simp [Experiment.distance,Experiment.elapsed,lab]
  rfl

theorem forward (l : lab.Link) : ‖(l.val.2-l.val.1).1‖ ≤ (l.val.2-l.val.1).2 := by
  obtain ⟨i,h⟩ := l.property
  exact (possible i _ _).mp h

theorem velocities : lab.speeds = Set.Icc 0 1 := by
  ext s
  constructor
  · rintro ⟨i,l,ht,he⟩
    have h := forward l
    rw [← (delta i l).1,← (delta i l).2] at h
    refine ⟨nonneg_of_mul_nonneg_left (he ▸ NNReal.coe_nonneg (lab.distance i l)) ht,?_⟩
    exact le_of_mul_le_mul_right (by rw [one_mul,← he]; exact h) ht
  · rintro ⟨hs,h₁⟩
    have can := (possible 0 0 (s,1)).mpr (by simpa [abs_of_nonneg hs] using h₁)
    let l : lab.Link := ⟨(0,(s,1)),0,can⟩
    refine ⟨0,l,?_,?_⟩
    · rw [(delta 0 l).2]
      norm_num [l]
    · rw [(delta 0 l).1,(delta 0 l).2]
      simp [l,abs_of_nonneg hs]

theorem model : A19 lab.prob ∧ A19.records lab ∧ A20 lab.elapsed ∧
    A21 lab.elapsed lab.distance ∧ A21.trials lab ∧ lab.limit = 1 := by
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
  · have can := (possible 0 0 (1,1)).mpr (by norm_num)
    refine ⟨0,⟨(0,(1,1)),0,can⟩,?_⟩
    rw [(delta _ _).1]
    norm_num
  · rw [velocities]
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
end FromAxioms
