import math.SignalCalibration
import math.RodCalibration
import math.CausalFrames

/-!
# From a record-transfer experiment to light signals and frame order

No chart is supplied as a bijection. The assumed speed limit may be a
loose upper bound. Take the maximum of the measured speeds and use
replay to realize its entire boundary. Relays give the interior.
An order test then distinguishes the boundary from the interior without
requiring the observers to agree on a spatial direction or a clock.
-/

namespace Theory
noncomputable section
open Set SignalAccess Causality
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

namespace RecordSignals
variable {F X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {D : Experiment F X E}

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

variable (D)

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
end RecordSignals.Example
end
end Theory

namespace Theory.RecordSignals
variable {F X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A recorded pair at positive time separation for which a signal cannot be sent. -/
def Gap (D : Experiment F X E) : Prop :=
  ∃ i x y, 0 < (D.chart i y - D.chart i x).2 ∧ ¬ D.can i x y

end Theory.RecordSignals
