import math.RecordSignals
import math.SignalOrder

/-! # Transporting a bound from coordinate relations to labeled edges -/
namespace Theory.RecordSignals
open SignalAccess SignalOrder
open scoped NNReal

variable {F X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Experiment F X E}

/-- This relation on coordinates makes no injectivity assumption on
the labeling function. Different representatives can be used at a relay. -/
def Route (D : Experiment F X E) (i : F) (p q : E × ℝ) : Prop :=
  ∃ x y, D.chart i x = p ∧ D.chart i y = q ∧ D.can i x y

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem route_trans
    (locality : ∀ i x y, D.chart i x = D.chart i y → D.can i x y)
    (relay : ∀ i x y z, D.can i x y → D.can i y z → D.can i x z)
    (i : F) (p q r : E × ℝ) (a : Route D i p q) (b : Route D i q r) :
    Route D i p r := by
  obtain ⟨x,y,hx,hy,xy⟩ := a
  obtain ⟨u,v,hu,hv,uv⟩ := b
  exact ⟨x,v,hx,hv,relay i x y v xy (relay i y u v (locality i y u (hy.trans hu.symm)) uv)⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem route_iff
    (locality : ∀ i x y, D.chart i x = D.chart i y → D.can i x y)
    (relay : ∀ i x y z, D.can i x y → D.can i y z → D.can i x z)
    (i : F) (x y : X) : Route D i (D.chart i x) (D.chart i y) ↔ D.can i x y := by
  constructor
  · rintro ⟨a,b,ha,hb,e⟩
    exact relay i x a y (locality _ _ _ ha.symm) (relay i a b y e (locality _ _ _ hb))
  exact fun h => ⟨x,y,rfl,rfl,h⟩

omit [NormedSpace ℝ E] in
theorem recorded_iff (available : ∀ i (l : D.Link), D.can i l.val.1 l.val.2) (s : ℝ) :
    Recorded (Route D) s ↔ s ∈ D.speeds := by
  constructor
  · rintro ⟨i,_,_,⟨x,y,rfl,rfl,h⟩,dt,e⟩
    exact ⟨i,⟨(x,y),i,h⟩,dt,e⟩
  · rintro ⟨i,l,dt,e⟩
    exact ⟨i,_,_,⟨_,_,rfl,rfl,available i l⟩,dt,e⟩

/-- Replay of a single speed covers every possible starting point. -/
theorem charts_onto [Nontrivial E] {v : ℝ} (pos : 0 < v)
    (fly : ∀ (i : F) (p q : E × ℝ), Flash v p q → Route D i p q) (i : F) :
    Function.Surjective (D.chart i) := by
  intro p
  obtain ⟨e,unit,_⟩ := direction (0 : E)
  have flash : Flash v p (p + (v • e,1)) :=
    flash_iff.mpr (by rw [add_sub_cancel_left]; simp [norm_smul,unit,abs_of_pos pos])
  obtain ⟨x,_,hx,_,_⟩ := fly i _ _ flash
  exact ⟨x,hx⟩

/-- A single positive-duration non-edge rules out reversed clocks
and bounds all displacements. Labels need not separate points. -/
theorem route_bound [Nontrivial E]
    (available : ∀ i (l : D.Link), D.can i l.val.1 l.val.2)
    (locality : ∀ i x y, D.chart i x = D.chart i y → D.can i x y)
    (relay : ∀ i x y z, D.can i x y → D.can i y z → D.can i x z)
    (fly : ∀ s ∈ D.speeds, ∀ (i : F) (p q : E × ℝ), Flash s p q → Route D i p q)
    (moving : ∃ s, 0 < s ∧ s ∈ D.speeds)
    (gap : ∃ i x y, 0 < (D.chart i y - D.chart i x).2 ∧ ¬ D.can i x y) :
    ∃ b : ℝ, 0 < b ∧ ∀ i l, 0 ≤ D.elapsed i l ∧
      (D.distance i l : ℝ) ≤ b * D.elapsed i l := by
  obtain ⟨v,hv,seen⟩ := moving
  have idle (i : F) (p : E × ℝ) : Route D i p p := by
    obtain ⟨x,rfl⟩ := charts_onto hv (fly v seen) i p
    exact ⟨x,x,rfl,rfl,locality _ _ _ rfl⟩
  obtain ⟨j,x,y,ht,fail⟩ := gap
  have missing := mt (route_iff locality relay j x y).mp fail
  obtain ⟨b,hb,bound⟩ := of_missing idle (route_trans locality relay)
    (fun s _ hs => fly s ((recorded_iff available _).mp hs))
    ⟨v,hv,(recorded_iff available _).mpr seen⟩ ⟨j,_,_,ht,missing⟩
  exact ⟨b,hb,fun i l => bound i _ _ ⟨_,_,rfl,rfl,available i l⟩⟩

/-- Conversely, once charts are onto, any finite bound excludes
a concrete displacement over a unit time interval. -/
theorem gap_of_bound [Nontrivial E] (i : F) (onto : Function.Surjective (D.chart i))
    {b : ℝ} (hb : 0 < b) (bound : ∀ l, (D.distance i l : ℝ) ≤ b * |D.elapsed i l|) :
    ∃ x y, 0 < (D.chart i y - D.chart i x).2 ∧ ¬ D.can i x y := by
  obtain ⟨e,unit,_⟩ := direction (0 : E)
  obtain ⟨x,hx⟩ := onto 0
  obtain ⟨y,hy⟩ := onto ((b+1) • e,1)
  refine ⟨x,y,by simp [hx,hy],fun h => ?_⟩
  have impossible : ‖(D.chart i y - D.chart i x).1‖ ≤ b * |(D.chart i y - D.chart i x).2| :=
    bound ⟨(x,y),i,h⟩
  simp [hx,hy,norm_smul,unit,abs_of_pos (show 0 < b+1 by linarith)] at impossible
  exact not_le_of_gt one_pos impossible

omit [NormedSpace ℝ E] in
/-- A bound on absolute displacement is enough to control the speed
set. Its definition already selects trips with positive duration. -/
theorem speeds_bounded {b : ℝ}
    (h : ∀ i l, (D.distance i l : ℝ) ≤ b * |D.elapsed i l|) :
    BddAbove D.speeds := by
  refine ⟨b,?_⟩
  rintro s ⟨i,l,ht,hs⟩
  have a := h i l
  rw [abs_of_pos ht,hs] at a
  exact le_of_mul_le_mul_right a ht

omit [NormedSpace ℝ E] in
/-- A positive observation and closure promote a finite supremum to a
largest observed speed. No assumption about reversed links is needed. -/
theorem speed_attained (bounded : BddAbove D.speeds)
    (moving : ∃ v, 0 < v ∧ v ∈ D.speeds) (closed : IsClosed D.speeds) :
    0 < D.limit ∧ IsGreatest D.speeds D.limit := by
  obtain ⟨v,hv,seen⟩ := moving
  have top : IsGreatest D.speeds D.limit := closed.isGreatest_csSup ⟨v,seen⟩ bounded
  exact ⟨hv.trans_le (top.2 seen),top⟩

end Theory.RecordSignals
