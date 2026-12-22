import math.PlanarCumulants

/-!
# Nonzero coefficients without knowing the planar one-loop limit

When the expansion exists, comparing ranks N and 2N removes the
unknown constant exactly. A fixed positive discrepancy at arbitrarily
large ranks detects the first handle coefficient. The two- and three-loop
tests use the rescaled cumulants themselves.
-/
namespace Theory.PlanarRates
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.Infrared Filter Topology

def across (f : Series) : Series := fun N => (N:ℝ)^2 * (f N - f (2*N))

def positive (f : Series) : Prop := ∃ a : ℝ, 0 < a ∧ ∃ᶠ N in atTop, a ≤ f N

def visible (f : Series) : Prop := positive (fun N => |f N|)

variable {f c : Series} {z : ℝ}

theorem positive_iff (t : Tendsto f atTop (𝓝 z)) : positive f ↔ 0 < z := by
  constructor
  · rintro ⟨a,h,e⟩
    exact h.trans_le (ge_of_tendsto_of_frequently t e)
  intro h
  exact ⟨z/2,half_pos h,(t.eventually (lt_mem_nhds (half_lt_self h))).frequently.mono
    (fun _ q => q.le)⟩

theorem visible_iff (t : Tendsto f atTop (𝓝 z)) : visible f ↔ z ≠ 0 :=
  (positive_iff t.abs).trans abs_pos

theorem double (h : evenExpansion f c) :
    Tendsto (across f) atTop (𝓝 ((3/4:ℝ)*c 1)) := by
  have t : Tendsto (next f (c 0)) atTop (𝓝 (c 1)) := leading (recurse.mp h).2
  have m : Tendsto (fun N : ℕ => 2*N) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun N => by dsimp; omega) tendsto_id
  have v := t.sub ((t.comp m).const_mul (1/4))
  rw [show c 1 - 1/4*c 1 = 3/4*c 1 by ring] at v
  refine v.congr ?_
  intro N
  rw [across,Function.comp_apply,next,next]
  push_cast
  ring

theorem handle_iff (h : evenExpansion f c) : visible (across f) ↔ c 1 ≠ 0 := by
  rw [visible_iff (double h)]
  simp

variable {Probe : ℕ → Type*}

def readings (f : ∀ k, Probe k → Series) : Prop :=
  (∃ p : Probe 2, positive (scale 1 (f 2 p))) ∧
  (∃ p : Probe 1, visible (across (f 1 p))) ∧
  (∃ p : Probe 3, visible (scale 2 (f 3 p)))

theorem tests {f c : ∀ k, Probe k → Series}
    (h : ∀ k, 0 < k → ∀ p, evenExpansion (scale (k-1) (f k p)) (c k p)) :
    readings f ↔ (∃ p : Probe 2, 0 < c 2 p 0) ∧
      (∃ p : Probe 1, c 1 p 1 ≠ 0) ∧ (∃ p : Probe 3, c 3 p 0 ≠ 0) := by
  refine and_congr (exists_congr (fun p => positive_iff (leading (h 2 (by decide) p))))
    (and_congr (exists_congr fun p => ?_)
      (exists_congr (fun p => visible_iff (leading (h 3 (by decide) p)))))
  apply handle_iff
  refine PlanarRates.congr ?_ (h 1 (by decide) p)
  filter_upwards with N
  simp [scale]

end
end Theory.PlanarRates
