import Mathlib
import math.Irreducible

/-!
# Uniqueness without choosing a preferred sequence of boxes

Suppose the construction extracts a convergent subfamily from each
increasing sequence of volumes. Any failure of full convergence can be
seen on two interlaced sequences, even with prescribed growing gaps.
This argument applies separately to every separated correlation.
-/
namespace Theory.VolumeSelection
noncomputable section
set_option autoImplicit false
open Filter Topology

abbrev Schedule := {p : ℕ → ℕ // StrictMono p}

def apart (gap : ℕ → ℕ) (p q : Schedule) :=
  ∀ n, p.val n + gap n < q.val n ∧ q.val n + gap n < p.val (n+1)

/-- Thin two given schedules simultaneously. The two retained index
sets may be different. -/
theorem interlace (a b : Schedule) (gap : ℕ → ℕ) :
    ∃ j k : Schedule,
      apart gap ⟨a.val ∘ j.val,a.property.comp j.property⟩
        ⟨b.val ∘ k.val,b.property.comp k.property⟩ := by
  let j : ℕ → ℕ := Nat.rec 0 (fun n i => b.val (a.val i + gap n + 1) + gap n + 1)
  let k := fun n => a.val (j n) + gap n + 1
  have first (n : ℕ) : a.val (j n) + gap n < b.val (k n) :=
    (Nat.lt_succ_self _).trans_le (b.property.id_le _)
  have second (n : ℕ) : b.val (k n) + gap n < a.val (j (n+1)) :=
    (Nat.lt_succ_self _).trans_le (a.property.id_le _)
  have hj : StrictMono j := by
    apply strictMono_nat_of_lt_succ
    intro n
    apply a.property.lt_iff_lt.mp
    have := first n
    have := second n
    omega
  have hk : StrictMono k := by
    apply strictMono_nat_of_lt_succ
    intro n
    apply b.property.lt_iff_lt.mp
    have := second n
    have := first (n+1)
    omega
  exact ⟨⟨j,hj⟩,⟨k,hk⟩,fun n => ⟨first n,second n⟩⟩

variable {X : Type*} [MetricSpace X] {f : ℕ → X} {v : Schedule → X}

def extracts (f : ℕ → X) (v : Schedule → X) :=
  ∀ p : Schedule, ∃ j : Schedule, Tendsto (f ∘ p.val ∘ j.val) atTop (𝓝 (v p))

theorem identifies (h : extracts f v) (p : Schedule) {x : X}
    (l : Tendsto (f ∘ p.val) atTop (𝓝 x)) : v p = x := by
  obtain ⟨j,e⟩ := h p
  exact tendsto_nhds_unique e (l.comp j.property.tendsto_atTop)

theorem two_limits (h : extracts f v) (hn : ¬∃ z, Tendsto f atTop (𝓝 z)) :
    ∃ a b : Schedule, ∃ x y, x ≠ y ∧ Tendsto (f ∘ a.val) atTop (𝓝 x) ∧
      Tendsto (f ∘ b.val) atTop (𝓝 y) := by
  let u : Schedule := ⟨id,strictMono_id⟩
  obtain ⟨a,ha⟩ := h u
  have fail : ¬Tendsto f atTop (𝓝 (v u)) := fun e => hn ⟨_,e⟩
  rw [Metric.tendsto_nhds] at fail
  push Not at fail
  obtain ⟨ε,hε,bad⟩ := fail
  obtain ⟨b,hb,k⟩ := extraction_of_frequently_atTop bad
  let w : Schedule := ⟨b,hb⟩
  obtain ⟨i,l⟩ := h w
  refine ⟨a,⟨b ∘ i.val,hb.comp i.property⟩,v u,v w,?_,ha,l⟩
  have d : ε ≤ dist (v w) (v u) :=
    ge_of_tendsto (l.dist tendsto_const_nhds) (Eventually.of_forall fun n => k (i.val n))
  intro e
  rw [e,dist_self] at d
  exact hε.not_ge d

theorem criterion (h : extracts f v) (gap : ℕ → ℕ) :
    (∃ z, Tendsto f atTop (𝓝 z)) ↔ ∀ p q, apart gap p q → v p = v q := by
  constructor
  · rintro ⟨z,l⟩ p q _
    exact (identifies h p (l.comp p.property.tendsto_atTop)).trans
      (identifies h q (l.comp q.property.tendsto_atTop)).symm
  intro same
  by_contra hn
  obtain ⟨a,b,x,y,ne,hx,hy⟩ := two_limits h hn
  obtain ⟨j,k,r⟩ := interlace a b gap
  have e := same _ _ r
  rw [identifies h ⟨a.val ∘ j.val,a.property.comp j.property⟩ (hx.comp j.property.tendsto_atTop),
    identifies h ⟨b.val ∘ k.val,b.property.comp k.property⟩ (hy.comp k.property.tendsto_atTop)] at e
  exact ne e

end
end Theory.VolumeSelection
