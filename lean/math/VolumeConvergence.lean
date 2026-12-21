import math.VolumeSelection

/-!
# From countably many comparisons to compact-uniform convergence

The input is subsequential compact-uniform convergence to continuous
functions. All possible selected limits agree if they agree on a dense
set, and the same test can be made just on interlaced pairs. The full
family then converges uniformly on each compact subset.
-/
namespace Theory.VolumeSelection
noncomputable section
set_option autoImplicit false
open Filter Set Topology

variable {A X : Type*} [TopologicalSpace A] [MetricSpace X]

def onCompacts (f : ℕ → A → X) (v : A → X) : Prop :=
  ∀ K : Set A, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ x ∈ K, dist (f n x) (v x) < ε

def refines (f : ℕ → A → X) (v : Schedule → A → X) : Prop :=
  ∀ p : Schedule, Continuous (v p) ∧
    ∃ j : Schedule, onCompacts (f ∘ p.val ∘ j.val) (v p)

variable {f : ℕ → A → X} {v : Schedule → A → X}

def full : Schedule := ⟨id,strictMono_id⟩

theorem onCompacts.pointwise {v : A → X} (h : onCompacts f v) (x : A) :
    Tendsto (fun n => f n x) atTop (𝓝 (v x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h {x} isCompact_singleton ε hε] with _ e
  exact e x (mem_singleton _)

theorem refines.pointwise (h : refines f v) (x : A) :
    extracts (fun n => f n x) (fun p => v p x) := by
  intro p
  obtain ⟨j,l⟩ := (h p).2
  exact ⟨j,l.pointwise x⟩

theorem full_limit (h : refines f v) (same : ∀ p, v p = v full) :
    onCompacts f (v full) := by
  intro K hK ε hε
  by_contra bad
  obtain ⟨p,hp,hb⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
  obtain ⟨j,l⟩ := (h ⟨p,hp⟩).2
  rw [same] at l
  obtain ⟨n,hn⟩ := (l K hK ε hε).exists
  exact hb (j.val n) hn

theorem from_dense (h : refines f v) {s : Set A} (d : Dense s)
    (tests : ∀ x ∈ s, ∃ z, Tendsto (fun n => f n x) atTop (𝓝 z)) :
    onCompacts f (v full) := by
  refine full_limit h fun p => ?_
  have closed := isClosed_eq (h p).1 (h full).1
  have incl : s ⊆ {x | v p x = v full x} := by
    intro x hx
    obtain ⟨z,l⟩ := tests x hx
    exact (identifies (h.pointwise x) p (l.comp p.property.tendsto_atTop)).trans
      (identifies (h.pointwise x) full l).symm
  exact funext fun x => closure_minimal incl closed (d x)

theorem dense_criterion (h : refines f v) {s : Set A} (d : Dense s) (gap : ℕ → ℕ) :
    onCompacts f (v full) ↔ ∀ p q, apart gap p q → ∀ x ∈ s, v p x = v q x := by
  constructor
  · intro lim p q hg x _
    exact (criterion (h.pointwise x) gap).mp ⟨_,lim.pointwise x⟩ p q hg
  intro tests
  apply from_dense h d
  intro x hx
  exact (criterion (h.pointwise x) gap).mpr (fun p q hg => tests p q hg x hx)

theorem countable_tests [TopologicalSpace.SeparableSpace A] (h : refines f v)
    (gap : ℕ → ℕ) :
    ∃ s : Set A, s.Countable ∧ Dense s ∧
      (onCompacts f (v full) ↔ ∀ p q, apart gap p q → ∀ x ∈ s, v p x = v q x) := by
  obtain ⟨s,c,d⟩ := TopologicalSpace.exists_countable_dense A
  exact ⟨s,c,d,dense_criterion h d gap⟩

end
end Theory.VolumeSelection
