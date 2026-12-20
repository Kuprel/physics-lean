import math.ThermalCount
import math.ThermalGravity
import math.BTZHeatIntegral

/-!
# Two calculations of the rotating BTZ entropy

Compare a window count of explicit cylinder states with a heat integral
on a family of regular black holes. The slope of the logarithm is fixed
by the spectrum. The circumference is that of the escape threshold. The
only matching data are the two charge units and the AdS vacuum.
-/
namespace Theory.ThermalCircle
noncomputable section
set_option autoImplicit false
open Filter Topology Real
open BTZQuotient (Escapes)

variable {n : ℕ} {L G E F : ℝ}

theorem same_scale (hn : 0 < n) (hL : 0 < L) (hG : 0 < G) (hv : vacuumMatch n L G)
    (he : 0 < E) (hf : 0 < F) :
    growth n E F = 2 * π * outer L G E F / (4*G) := by
  have a := radii hL hG he hf
  have t := BTZ.rotating_cardy hL hG a.order
  obtain ⟨m,j⟩ := a.charges hL hG
  have c : Holography.brownHenneaux L G = n/2 :=
    (calibration hn hL hG).mp hv ▸ central hn hL
  rw [m,j,mass,div_mul_cancel₀ _ hL.ne',angular,
    show (E+F+(E-F))/2 = E by ring,show (E+F-(E-F))/2 = F by ring,c,
    BTZ.cardy,BTZ.entropy] at t
  rw [growth,← t,show (n:ℝ)/2*E/6 = n*E/12 by ring,show (n:ℝ)/2*F/6 = n*F/12 by ring]

theorem agreement (hn : 0 < n) (hL : 0 < L) (hG : 0 < G) (hv : vacuumMatch n L G)
    (he : 0 < E) (hf : 0 < F) :
    Tendsto (logCount hn E F) atTop
      (𝓝 (BTZHeat.thermal L G (outer L G E F) (innerRadius L G E F))) := by
  rw [BTZHeat.circumference hL hG (separated hL hG he hf),← same_scale hn hL hG hv he hf]
  exact (microscopic hn he hf).2

/-- With the units fixed by the empty state, the measurable leading
coefficient and the causal boundary determine each other. -/
theorem escape_iff_count (hn : 0 < n) (hL : 0 < L) (hG : 0 < G) (hv : vacuumMatch n L G)
    (he : 0 < E) (hf : 0 < F) (p : ℝ) :
    (∀ r, Escapes L G (mass L E F) (angular E F) r ↔ p < r) ↔
      Tendsto (logCount hn E F) atTop (𝓝 (2*π*p/(4*G))) := by
  have t := (microscopic hn he hf).2
  rw [same_scale hn hL hG hv he hf] at t
  rw [unique_boundary hL hG he hf]
  constructor
  · rintro rfl
    exact t
  intro h
  exact mul_left_cancel₀ (by positivity : 2*π ≠ 0)
    ((div_left_inj' (by positivity : 4*G ≠ 0)).mp (tendsto_nhds_unique h t))

/-- A complete family with no spectrum, modularity, state count,
horizon, temperature or entropy assumptions. -/
theorem black_hole (hn : 0 < n) (hL : 0 < L) (he : 0 < E) (hf : 0 < F) :
    let g := newton n L
    let p := outer L g E F
    let q := innerRadius L g E F
    (∀ G : ℝ, 0 < G → (vacuumMatch n L G ↔ G = g)) ∧
    |q| < p ∧
    (∀ r, Escapes L g (mass L E F) (angular E F) r ↔ p < r) ∧
    (∃! T, BTZReadings.regular L g p q T) ∧
    (∀ᶠ s : ℝ in atTop, (window hn (s^2*E) (s^2*F)).Finite ∧
      0 < (window hn (s^2*E) (s^2*F)).ncard) ∧
    Tendsto (fun s : ℝ => spread hn (s^2*E) (s^2*F)) atTop (𝓝 0) ∧
    Tendsto (logCount hn E F) atTop (𝓝 (BTZHeat.thermal L g p q)) ∧
    BTZHeat.thermal L g p q = 2*π*p/(4*g) := by
  intro g p q
  have hg : 0 < g := newton_pos hn hL
  have h : |q| < p := separated hL hg he hf
  refine ⟨fun _ hG => calibration hn hL hG,h,horizon hL hg he hf,
    ⟨_,(BTZReadings.regular_iff hL hg h _).mpr rfl,
      fun _ ht => (BTZReadings.regular_iff hL hg h _).mp ht⟩,
    populated hn he hf,(microscopic hn he hf).1,agreement hn hL hg (calibrated hn hL) he hf,
    BTZHeat.circumference hL hg h⟩

end
end Theory.ThermalCircle
