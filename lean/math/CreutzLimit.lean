import math.CreutzCells

/-!
# Supporting slopes from finite rectangles

The microscopic ratios are evaluated in the time, period, cutoff
filter of U27. A comparison of the interior cell forces with the
four corner forces and a limit for the macroscopic square give the
support inequalities, even when either endpoint time gives the
larger force. These are explicit hypotheses on the Wilson data.
-/
namespace Theory.Creutz
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.Infrared ForceTauberian Filter Topology Set

theorem iterated {A B : Type*} {l : Filter A} {m : Filter B}
    {f : A → B → ℝ} {g : A → ℝ} {z : ℝ}
    (a : ∀ᶠ x in l, Tendsto (f x) m (𝓝 (g x))) (b : Tendsto g l (𝓝 z)) :
    Tendsto (fun x => f x.1 x.2) (l.curry m) (𝓝 z) := by
  intro s hs
  obtain ⟨v,u,o,j⟩ := mem_nhds_iff.mp hs
  apply mem_curry_iff.mpr
  filter_upwards [a,b.eventually (o.mem_nhds j)] with x e p
  exact e (mem_of_superset (o.mem_nhds p) u)

theorem boxed {w : ℕ → ℕ → ℝ} {z : ℝ} (a : infiniteBox w z) :
    Tendsto (fun x => w x.1 x.2) (atTop.curry atTop) (𝓝 z) := by
  obtain ⟨g,e,v⟩ := a
  exact iterated e v

def fine (p : Loops) (R : ℕ) (x : Box) := p.force R x.1 x.2.1 x.2.2

def coarse (p : Loops) (R : ℕ) (x : Box) := patch p R x.1 x.2.1 x.2.2

def tick (x : Box) : Box := (x.1+1,x.2)

theorem later : Tendsto tick late late := by
  intro s hs
  exact mem_curry_iff.mpr ((tendsto_add_atTop_nat 1).eventually (mem_curry_iff.mp hs))

variable {p : Loops} {R : ℕ} {z : ℝ} {F V : ℕ → ℝ}

theorem cofinal : late.NeBot := by
  constructor
  intro e
  have h : ∀ᶠ _x in late, False := by rw [e]; simp
  obtain ⟨_,p⟩ := (eventually_curry_iff.mp h).exists
  obtain ⟨_,q⟩ := (eventually_curry_iff.mp p).exists
  exact q.exists.choose_spec

attribute [local instance] cofinal

theorem limiting (a : p.staticForce R z) : Tendsto (fine p R) late (𝓝 z) := by
  obtain ⟨f,e,b⟩ := a
  have g : ∀ᶠ T in atTop, Tendsto (fun x : ℕ × ℕ => p.force R T x.1 x.2)
      (atTop.curry atTop) (𝓝 (f T)) := e.mono fun T v => boxed (w := p.force R T) v.2
  exact iterated (f := fun (T : ℕ) (x : ℕ × ℕ) => p.force R T x.1 x.2)
    (g := f) (m := atTop.curry atTop) g b

theorem determined {y : ℝ} (a : p.staticForce R y) (b : p.staticForce R z) : y = z :=
  tendsto_nhds_unique (limiting a) (limiting b)

def control (p : Loops) (R : ℕ) (x : Box) :=
  let d := p.denominator x.2.2
  let w := p.W x.2.1 x.2.2
  positive w (R*d) (x.1*d) d ∧ ∀ i j : ℕ, i < d → j < d →
    min (fine p (R+1) x) (fine p (R+1) (tick x)) ≤ localForce w d (R*d+i) (x.1*d+j) ∧
    localForce w d (R*d+i) (x.1*d+j) ≤ max (fine p R x) (fine p R (tick x))

theorem comparison (x : Box) (b : 0 < p.denominator x.2.2) (c : control p R x) :
    min (fine p (R+1) x) (fine p (R+1) (tick x)) ≤ coarse p R x ∧
    coarse p R x ≤ max (fine p R x) (fine p R (tick x)) :=
  squeeze c.1 b (fun _ _ i j => (c.2 _ _ i j).1) (fun _ _ i j => (c.2 _ _ i j).2)

theorem support_step (a : forceData p F) (h : 0 < R)
    (c : ∀ᶠ x in late, control p R x) (v : Tendsto (coarse p R) late (𝓝 z)) :
    F (R+1) ≤ z ∧ z ≤ F R := by
  have u : ∀ᶠ x in late, 0 < p.denominator x.2.2 :=
    eventually_curry_iff.mpr (Eventually.of_forall fun _ =>
      eventually_curry_iff.mpr (Eventually.of_forall fun _ =>
        a.1.eventually (eventually_gt_atTop 0)))
  have k := (u.and c).mono fun x e => comparison x e.1 e.2
  have w := limiting (a.2 R h)
  have l := limiting (a.2 (R+1) (by omega))
  have r := l.min (l.comp later)
  have s := w.max (w.comp later)
  rw [min_self] at r
  rw [max_self] at s
  exact ⟨le_of_tendsto_of_tendsto r v (k.mono fun _ g => g.1),
    le_of_tendsto_of_tendsto v s (k.mono fun _ g => g.2)⟩

def rectangular (p : Loops) (V : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, (∀ᶠ x in late, control p R x) ∧
    Tendsto (coarse p R) late (𝓝 (V (R+1)-V R))

theorem supporting (a : forceData p F) (l : rectangular p V) : supports V F := by
  obtain ⟨n,h⟩ := eventually_atTop.1 (l.and (eventually_gt_atTop 0))
  have w (R : ℕ) (q : n ≤ R) := support_step a (h R q).2 (h R q).1.1 (h R q).1.2
  exact supports_of_bounds (fun r g => (w r g).2) (fun r g => (w r g).1)

theorem sufficient {M : Type*} {loops : M → Loops} {m : M} {σ b : ℝ}
    (a : forceData (loops m) F) (l : rectangular (loops m) V)
    (s : 0 < σ) (e : expansion V σ b (Real.pi/12)) :
    UnsolvedTargets.confiningStringForce loops := by
  have j := correction e (supporting a l)
  exact ⟨m,a.1,F,a.2,σ,s,leading j,j⟩

end
end Theory.Creutz
