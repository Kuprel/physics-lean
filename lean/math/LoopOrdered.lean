import math.CreutzLimit
import math.LoopReadings

/-!
# Obtaining all three limits of the static force

The scale tests run separately at fixed period, in the ordered
volume filter, and in the ordered time filter. At the last stage the
coarse limiting values determine the static force. Inner limits are
proved before the outer limits are extracted.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open Filter Topology UnsolvedTargets.Infrared

def boxes : Filter (ℕ × ℕ) := atTop.curry atTop

theorem inhabited_boxes : boxes.NeBot := by
  constructor
  intro e
  have h : ∀ᶠ _x in boxes, False := by rw [e]; simp
  obtain ⟨_,a⟩ := (eventually_curry_iff.mp h).exists
  exact a.exists.choose_spec

attribute [local instance] inhabited_boxes Creutz.cofinal

def Slices (u : Box → Frame) : Prop :=
  ∀ᶠ T in atTop,
    (∀ᶠ v in atTop, ∃ m, Probes atTop (fun n => u (T,v,n)) m) ∧
    ∃ m, Probes boxes (fun x => u (T,x)) m

def Tested (u : Box → Frame) (F : ℝ) : Prop :=
  Slices u ∧ ∃ m, Probes late u m ∧ Tendsto m atTop (𝓝 F)

def Represents (p : Loops) (R : ℕ) (u : Box → Frame) : Prop :=
  ∀ᶠ x in late, (u x).valid ∧ p.positive R x.1 x.2.1 x.2.2 ∧
    (u x).fine = p.force R x.1 x.2.1 x.2.2

variable {p : Loops} {R : ℕ} {u : Box → Frame} {F : ℝ}

theorem limit_congr {X : Type*} {l : Filter X} [l.NeBot] {t : X → Frame} {f : X → ℝ}
    (a : ∃ m, Probes l t m) (b : ∀ᶠ x in l, (t x).valid ∧ (t x).fine = f x) :
    ∃ z, Tendsto f l (𝓝 z) := by
  obtain ⟨m,h⟩ := a
  obtain ⟨z,k,_⟩ := h.converges (b.mono fun _ e => e.1)
  exact ⟨z,k.congr' (b.mono fun _ e => e.2)⟩

theorem Slices.limits (s : Slices u) (a : Represents p R u) :
    ∀ᶠ T in atTop, ∃ z, infiniteBox (p.force R T) z := by
  filter_upwards [s,eventually_curry_iff.mp a] with T h b
  have x : ∀ᶠ q in boxes, (u (T,q)).valid ∧ (u (T,q)).fine = p.force R T q.1 q.2 :=
    b.mono fun _ e => ⟨e.1,e.2.2⟩
  obtain ⟨z,d⟩ := limit_congr h.2 x
  refine ⟨z,IteratedReadings.recover (f := p.force R T) ?_ d⟩
  filter_upwards [h.1,eventually_curry_iff.mp x] with v t l
  exact limit_congr t l

theorem recover_box {w : ℕ → ℕ → ℝ} {z : ℝ}
    (h : ∃ b, infiniteBox w b)
    (a : Tendsto (fun q : ℕ × ℕ => w q.1 q.2) boxes (𝓝 z)) : infiniteBox w z := by
  obtain ⟨y,b⟩ := h
  have c : z = y := tendsto_nhds_unique a (Creutz.boxed (w := w) b)
  rwa [c]

theorem timed {f : ℕ → ℕ → ℕ → ℝ} (e : ∀ᶠ T in atTop, ∃ z, infiniteBox (f T) z)
    (w : Tendsto (fun x : Box => f x.1 x.2.1 x.2.2) late (𝓝 F)) :
    ∃ g, (∀ᶠ T in atTop, infiniteBox (f T) (g T)) ∧ Tendsto g atTop (𝓝 F) := by
  have k : ∀ᶠ T in atTop, ∃ z,
      Tendsto (fun x : ℕ × ℕ => f T x.1 x.2) boxes (𝓝 z) := by
    filter_upwards [e] with T t
    obtain ⟨z,q⟩ := t
    exact ⟨z,Creutz.boxed (w := f T) q⟩
  change Tendsto (fun x : ℕ × ℕ × ℕ => f x.1 x.2.1 x.2.2) (atTop.curry boxes) (𝓝 F) at w
  obtain ⟨g,t,h⟩ := IteratedReadings.recover (l:=atTop) (m:=boxes)
    (f := fun T (x : ℕ × ℕ) => f T x.1 x.2) k w
  refine ⟨g,?_,h⟩
  filter_upwards [e,t] with T q r
  exact recover_box q r

theorem Represents.positive (a : Represents p R u) :
    ∀ᶠ T in atTop, ∀ᶠ v in atTop, ∀ᶠ n in atTop, p.positive R T v n :=
  a.mono fun _ e => e.2.1

theorem Tested.late_force (s : Tested u F) (a : Represents p R u) :
    Tendsto (fun x : Box => p.force R x.1 x.2.1 x.2.2) late (𝓝 F) := by
  obtain ⟨m,b,d⟩ := s.2
  exact (b.identified (a.mono fun _ e => e.1) d).congr' (a.mono fun _ e => e.2.2)

theorem Tested.static (s : Tested u F) (a : Represents p R u) :
    p.staticForce R F := by
  obtain ⟨g,t,h⟩ := timed (f := p.force R) (s.1.limits a) (s.late_force a)
  exact ⟨g,a.positive.and t,h⟩

theorem conclude {M : Type*} {t : M → Loops} {model : M}
    {F V : ℕ → ℝ} {σ b : ℝ} (d : Tendsto (t model).denominator atTop atTop)
    (s : ∀ R, 0 < R → ∃ u, Represents (t model) R u ∧ Tested u (F R))
    (v : ForceTauberian.supports V F) (k : 0 < σ)
    (e : ForceTauberian.expansion V σ b (Real.pi/12)) :
    UnsolvedTargets.confiningStringForce t := by
  have h := ForceTauberian.correction e v
  refine ⟨model,d,F,?_,σ,k,ForceTauberian.leading h,h⟩
  intro R p
  obtain ⟨u,a,l⟩ := s R p
  exact l.static a

end
end Theory.LoopBounds
