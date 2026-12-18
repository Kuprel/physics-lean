import math.PowerCalibration
import math.CopyComparison

/-!
# A common inverse-square coefficient

The radial equation fixes the exponent in three dimensions. Its integration
constant may still depend on the source. Ordering finite sums of copies
of two sources gives an independent criterion for one common coefficient.
No numerical value for that coefficient is assumed or calculated.
-/
namespace Theory.GravitationalCoupling
open PowerTails StaticExperiments CopyComparison Set Filter Topology

variable {S : Type*}

/-- A universal inverse-square tail for an arbitrary family of functions.
Zero and negative source weights impose no condition. -/
def gravitationalCoupling (energy : S → ℝ) (acc : S → ℝ → ℝ) : Prop :=
  ∃ G : ℝ, 0 < G ∧ Calibrated energy acc 2 G

theorem power_iff (k : ℕ) :
    gravitationalCoupling (fun _ : Unit => 1) (inversePower k).bare ↔ k = 2 :=
  (power_calibration k 2).trans eq_comm

/-- One positive-energy source makes the coefficient identifiable. -/
theorem coupling_unique (energy : S → ℝ) (acc : S → ℝ → ℝ)
    {s : S} (hs : 0 < energy s) (h : gravitationalCoupling energy acc) :
    ∃! G : ℝ, 0 < G ∧ Calibrated energy acc 2 G := by
  obtain ⟨G,hG,law⟩ := h
  refine ⟨G,⟨hG,law⟩,?_⟩
  rintro H ⟨hH,e⟩
  exact (calibration_unique energy acc hs hH.ne' hG.ne' e law).2

/-- For an input family without positive weights every positive coefficient works. -/
theorem vacuous {energy : S → ℝ} (hn : ∀ s, energy s ≤ 0)
    (acc : S → ℝ → ℝ) (G : ℝ) : Calibrated energy acc 2 G :=
  fun s hs => ((hn s).not_gt hs).elim

/-- A vanishing radial divergence outside the source. -/
def Exterior (f : ℝ → ℝ) (R : ℝ) : Prop :=
  ∀ r > R, ∃ v : ℝ, HasDerivAt f v r ∧ r * v + 2 * f r = 0

/-- The radial equation conserves the flux on the entire exterior interval. -/
theorem conserved {f : ℝ → ℝ} {R : ℝ} (h : Exterior f R) {r t : ℝ}
    (hr : R < r) (ht : R < t) : r^2 * f r = t^2 * f t := by
  have zero : ∀ x ∈ Ioi R, HasDerivAt (fun u => u^2 * f u) 0 x := by
    intro x hx
    obtain ⟨v,d,e⟩ := h x hx
    have der : HasDerivAt (fun u : ℝ => u^2 * f u)
        (2 * x * f x + x^2 * v) x := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, Pi.pow_apply,
        Pi.mul_apply] using! ((hasDerivAt_id' x).pow 2).mul d
    have eq : 2 * x * f x + x^2 * v = 0 := by linear_combination x * e
    rw [eq] at der
    exact der
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun x hx => (zero x hx).differentiableAt.differentiableWithinAt)
    (fun {x} hx => (zero x hx).deriv) hr ht

theorem inverse_square {f : ℝ → ℝ} {R : ℝ} (h : Exterior f R)
    {r t : ℝ} (hr : R < r) (ht : R < t) (pos : 0 < r) :
    f r = t^2 * f t / r^2 := by
  rw [eq_div_iff (pow_ne_zero 2 pos.ne'), mul_comm]
  exact conserved h hr ht

/-- The coefficient is determined at any one exterior radius. -/
theorem exterior_limit {f : ℝ → ℝ} {R t : ℝ} (h : Exterior f R) (ht : R < t) :
    Tendsto (fun r => r^2 * f r) atTop (𝓝 (t^2 * f t)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop R] with r hr
  exact (conserved h hr ht).symm

variable {energy : S → ℝ} {acc : S → ℝ → ℝ}

/-- Only the tails need to settle. The order criterion is necessary
and sufficient even with arbitrary errors that vanish after rescaling. -/
theorem coupling_iff_order {flux : S → ℝ} {s₀ : S}
    (hs : 0 < energy s₀) (hf : 0 < flux s₀)
    (lim : ∀ s, 0 < energy s → Tendsto (fun r => r^2 * acc s r) atTop (𝓝 (flux s))) :
    gravitationalCoupling energy acc ↔ PreservesOrder energy flux := by
  rw [proportional_iff energy flux hs hf]
  constructor
  · intro law
    obtain ⟨G,⟨pos,h⟩,uniq⟩ := coupling_unique energy acc hs law
    refine ⟨G,⟨pos,fun s p => tendsto_nhds_unique (lim s p) (h s p)⟩,?_⟩
    rintro c ⟨hc,e⟩
    exact uniq c ⟨hc,fun s p => e s p ▸ lim s p⟩
  · rintro ⟨c,⟨hc,e⟩,_⟩
    exact ⟨c,hc,fun s p => e s p ▸ lim s p⟩

/-- Local radial equations, one positive reading and comparisons of
finite copies suffice for a unique universal coefficient. -/
theorem universal_of_exterior {R t : S → ℝ} {s₀ : S}
    (ext : ∀ s, 0 < energy s → Exterior (acc s) (R s))
    (outside : ∀ s, 0 < energy s → R s < t s)
    (hs : 0 < energy s₀) (hf : 0 < t s₀ ^ 2 * acc s₀ (t s₀))
    (cmp : PreservesOrder energy (fun s => t s ^ 2 * acc s (t s))) :
    ∃! G : ℝ, 0 < G ∧ Calibrated energy acc 2 G := by
  apply coupling_unique energy acc hs
  exact (coupling_iff_order (flux := fun s => t s ^ 2 * acc s (t s)) hs hf
    (fun s p => exterior_limit (ext s p) (outside s p))).mpr cmp

/-- Even exact inverse-square tails can give incompatible coefficients
for two inputs of the same weight. -/
theorem unequal_strengths {a b : ℝ} (ne : a ≠ b) :
    ¬ gravitationalCoupling (fun _ : Bool => 1)
      (fun s r => (if s then a else b) * r⁻¹ ^ 2) := by
  rintro ⟨G,_,p⟩
  have ha := tendsto_nhds_unique (constant_times 2 a) (p true one_pos)
  have hb := tendsto_nhds_unique (constant_times 2 b) (p false one_pos)
  exact ne (ha.trans hb.symm)

end Theory.GravitationalCoupling
