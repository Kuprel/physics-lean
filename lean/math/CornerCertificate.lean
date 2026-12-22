import math.CornerGrid

/-!
# Finite tests for the comparison away from the self-dual point

A single mesh with certified errors suffices. Conversely, a strict
maximum with a continuous lowest level on the closed band will pass
every sufficiently fine mesh with errors tending to zero. Neither the
variation bound nor the input data on the mesh are postulated in U30.
-/
namespace Theory.SelfDualCorner
noncomputable section
set_option autoImplicit false
open UnsolvedTargets AdSCharges Set Filter Topology Metric

def lowest (S : ℂ → Set ℝ) (d : ℂ → ℝ) := ∀ τ, chamber τ → IsLeast (S τ) (d τ)

def samples (S : ℂ → Set ℝ) (a r : ℝ) (Y m : ℕ) (ε : ℝ) :=
  ∀ i ≤ m, ∀ j ≤ 2*m*Y, node m i j ∈ band (r/2) Y →
    ∃ x ∈ S (node m i j), x + ε < a

def variation (d : ℂ → ℝ) (r : ℝ) (Y m : ℕ) (ε : ℝ) :=
  ∀ z ∈ band (r/2) Y, ∀ τ ∈ band r Y, dist z τ < 1/(m:ℝ) → d τ ≤ d z + ε

variable {d : ℂ → ℝ} {S : ℂ → Set ℝ} {r ε : ℝ} {m Y : ℕ}

theorem strict_iff (a : lowest S d) :
    selfDualScalarMaximum S ↔ ∀ τ, chamber τ → τ ≠ corner → d τ < d corner := by
  refine ⟨?_,fun h => ⟨d,a _ in_chamber,fun z u => ⟨a z u,h z u⟩⟩⟩
  rintro ⟨f,h,k⟩ τ u n
  rw [(a τ u).unique (k τ u).1,(a _ in_chamber).unique h]
  exact (k τ u).2 n

theorem finite_test (a : lowest S d)
    (corner_bound : ∀ τ, chamber τ → τ ≠ corner → dist τ corner < r → d τ < d corner)
    (cusp : ∀ τ, chamber τ → (Y:ℝ) < τ.im → d τ < d corner)
    (p : 0 < m) (q : 1/(m:ℝ) ≤ r/2) (h : variation d r Y m ε)
    (t : samples S (d corner) r Y m ε) : selfDualScalarMaximum S := by
  apply (strict_iff a).mpr
  intro τ u n
  rcases lt_or_ge (dist τ corner) r with b|b
  · exact corner_bound τ u n b
  rcases lt_or_ge (Y:ℝ) τ.im with c|c
  · exact cusp τ u c
  have w : τ ∈ band r Y := ⟨u,b,c⟩
  obtain ⟨i,s,j,v,g,l⟩ := grid p q w
  obtain ⟨x,z,k⟩ := t i s j v g
  exact (h _ g τ w l).trans_lt ((add_le_add_left ((a _ g.1).2 z) _).trans_lt k)

theorem necessary_samples (a : lowest S d) (b : selfDualScalarMaximum S) (p : 0 < r)
    (v : ContinuousOn d (band (r/2) Y)) {E : ℕ → ℝ}
    (t : Tendsto E atTop (𝓝 0)) :
    ∀ᶠ m in atTop, samples S (d corner) r Y m (E m) := by
  have k (τ : ℂ) (h : τ ∈ band (r/2) Y) : d τ < d corner := by
    refine (strict_iff a).mp b τ h.1 ?_
    exact dist_pos.mp ((half_pos p).trans_le h.2.1)
  obtain ⟨η,c,g⟩ := band_margin v k
  filter_upwards [t.eventually (gt_mem_nhds c)] with m e i _ j _ h
  exact ⟨_,(a _ h.1).1,(add_lt_add_right e _).trans (g _ h)⟩

theorem mesh_criterion (a : lowest S d) (p : 0 < r)
    (corner_bound : ∀ τ, chamber τ → τ ≠ corner → dist τ corner < r → d τ < d corner)
    (cusp : ∀ τ, chamber τ → (Y:ℝ) < τ.im → d τ < d corner)
    (v : ContinuousOn d (band (r/2) Y)) {E : ℕ → ℝ}
    (t : Tendsto E atTop (𝓝 0)) (err : ∀ᶠ m in atTop, variation d r Y m (E m)) :
    selfDualScalarMaximum S ↔ ∃ᶠ m in atTop, samples S (d corner) r Y m (E m) := by
  refine ⟨fun h => (necessary_samples a h p v t).frequently,fun b => ?_⟩
  have small : ∀ᶠ m : ℕ in atTop, 1/(m:ℝ) < r/2 :=
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos p))
  obtain ⟨m,h,l,g,e⟩ := (b.and_eventually ((eventually_gt_atTop 0).and (small.and err))).exists
  exact finite_test a corner_bound cusp l g.le e h

end
end Theory.SelfDualCorner
