import math.LaplacePressure
import math.PressureScaling

/-!
# Successive thermodynamic limits

Only the pressures have to be compared as the two regulators are removed.
The traces of energy need not be differentiated term by term or assumed
to converge. The pressure of each limiting theory must be smooth at the
temperatures in question. The last limit needs only a leading power.
-/

namespace Theory.PressureSlope
noncomputable section
open Filter Set Topology Real

/-- A response with the energy sign convention. -/
def Energy (p e : ℝ → ℝ) : Prop :=
  ∀ x, 0 < x → Supports (Ioi 0) p x (-e x)

def measured (p : ℝ → ℝ) (x : ℝ) := -deriv p x

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ}

theorem energy_limit [l.NeBot] {P E : ι → ℝ → ℝ} {p : ℝ → ℝ}
    (h : ∀ᶠ i in l, Energy (P i) (E i))
    (lim : ∀ x, 0 < x → Tendsto (fun i => P i x) l (𝓝 (p x)))
    (reg : ∀ x, 0 < x → DifferentiableAt ℝ p x) :
    Energy p (measured p) ∧ ∀ x, 0 < x → Tendsto (fun i => E i x) l (𝓝 (measured p x)) := by
  have u (x : ℝ) (hx : 0 < x) :
      Tendsto (fun i => -E i x) l (𝓝 (deriv p x)) :=
    response (f := P) (Ioi_mem_nhds hx) lim
      (h.mono fun _ hi => hi x hx) (reg x hx).hasDerivAt
  constructor
  · intro x hx
    rw [measured,neg_neg]
    exact limit hx lim (u x hx) (h.mono fun _ hi => hi x hx)
  · intro x hx
    simpa [measured] using (u x hx).neg

theorem Energy.scale {p e : ℝ → ℝ} (h : Energy p e) {d : ℝ} (hd : 0 < d) :
    Energy (fun x => p x / d) (fun x => e x / d) := by
  intro x hx y hy
  dsimp
  rw [← neg_div,div_mul_eq_mul_div,← sub_div]
  exact (div_le_div_iff_of_pos_right hd).mpr (h x hx y hy)

/-- The inner regulator `l` is removed first. The two responses and their
low-temperature limit are all conclusions. -/
theorem successive [l.NeBot] [m.NeBot] {P E : κ → ι → ℝ → ℝ}
    {Q : κ → ℝ → ℝ} {p : ℝ → ℝ} {c b S : ℝ}
    (first : ∀ᶠ k in m, (∀ᶠ i in l, Energy (P k i) (E k i)) ∧
      (∀ x, 0 < x → Tendsto (fun i => P k i x) l (𝓝 (Q k x))) ∧
      (∀ x, 0 < x → DifferentiableAt ℝ (Q k) x))
    (second : ∀ x, 0 < x → Tendsto (fun k => Q k x) m (𝓝 (p x)))
    (reg : ∀ x, 0 < x → DifferentiableAt ℝ p x)
    (asymp : Tendsto (fun t : ℝ => (p t - S) / t ^ (-b)) atTop (𝓝 c)) :
    (∀ᶠ k in m, ∀ x, 0 < x →
      Tendsto (fun i => E k i x) l (𝓝 (measured (Q k) x))) ∧
    (∀ x, 0 < x → Tendsto (fun k => measured (Q k) x) m (𝓝 (measured p x))) ∧
    Tendsto (fun T : ℝ => measured p T⁻¹ / T ^ (b+1)) (𝓝[>] 0) (𝓝 (c*b)) := by
  have step := first.mono fun k g => energy_limit g.1 g.2.1 g.2.2
  obtain ⟨hp,hq⟩ := energy_limit (P := Q) (E := fun k => measured (Q k))
    (step.mono fun _ h => h.1) second reg
  exact ⟨step.mono fun _ h => h.2,hq,
    thermal (a := measured p) ((eventually_gt_atTop 0).mono fun _ ht => hp _ ht) asymp⟩

end
end Theory.PressureSlope

namespace Theory.LaplacePressure
noncomputable section
open PressureSlope

theorem Data.energy {ι : Type*} {w E : ι → ℝ} {p : ℝ → ℝ} (h : Data w E p) :
    Energy p (mean w E) := fun _ hx => h.support hx

end
end Theory.LaplacePressure
