import math.ConicalRoots
import math.ConicalHeat
import math.ThermalCount

/-!
# From the logarithm of a circle-state count to a spherical area

The two proofs meet here. The microscopic calculation uses no gravity
parameters. The four-dimensional heat integral uses no state counts.
The comparison is at fixed copy number and high excitation, with the
scale selected by the empty state.
-/
namespace Theory.ThermalSphere
noncomputable section
set_option autoImplicit false
open Real Filter Topology
open ThermalCircle (growth microscopic logCount spread window populated)

variable {n : ℕ} {L G m e E F p s : ℝ}

theorem radical (hn : 0 < n) (hx : 0 < E) :
    √((n:ℝ)*E/12) = (n:ℝ)/12*chiral n E := by
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold chiral
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),mul_pow,
    sq_sqrt (by positivity)]
  field_simp

theorem comparison (hn : 0 < n) (hL : 0 < L) (hE : 0 < E) (hF : 0 < F) :
    growth n E F = π*sectionScale L*outer n L E F/newton n L := by
  have := positive_scale hL
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [growth,radical hn hE,radical hn hF,outer,newton]
  field_simp
  ring

theorem agreement (hn : 0 < n) (hL : 0 < L) (hG : 0 < G) (hv : Calibrated n L G)
    (hE : 0 < E) (hF : 0 < F) :
    Tendsto (logCount hn E F) atTop (𝓝 (thermal L G (outer n L E F) (innerRoot n L E F))) := by
  rw [integrated hL hG (separated hn hL hE hF),(calibration hn hL hG).mp hv,
    ←comparison hn hL hE hF]
  exact (microscopic hn hE hF).2

/-- For matched charges a positive candidate horizon is the threshold
for all escaping signals exactly when its sphere has the area inferred
from the high-energy count. -/
theorem escape_iff_count (hn : 0 < n) (hL : 0 < L) (hG : 0 < G) (hv : Calibrated n L G)
    (hE : 0 < E) (hF : 0 < F) (hm : Match L G E F m e) (hp : 0 < p) :
    (∀ r, Escapes L m e r ↔ p < r) ↔
      Tendsto (logCount hn E F) atTop (𝓝 (area L m e p/(4*G))) := by
  obtain rfl := (calibration hn hL hG).mp hv
  obtain ⟨rfl,rfl⟩ := (matching hn hL).mp hm
  rw [unique_boundary hn hL hE hF,surface hL hp]
  have a := (microscopic hn hE hF).2
  rw [comparison hn hL hE hF] at a
  constructor
  · rintro rfl
    convert a using 2
    ring
  intro d
  have t := tendsto_nhds_unique d a
  have := positive_scale hL
  field_simp at t
  exact t

theorem scale (hn : 0 < n) (hL : 0 < L) (hE : 0 < E) (hF : 0 < F) (hs : 0 < s) :
    let p := outer n L E F
    let q := innerRoot n L E F
    let G := newton n L
    Match L G (s^2*E) (s^2*F) (parameter L (s*p) (s*q)) (momentum L (s*p) (s*q)) ∧
    (∀ r, Escapes L (parameter L (s*p) (s*q)) (momentum L (s*p) (s*q)) r ↔ s*p < r) ∧
    thermal L G (s*p) (s*q) = s*growth n E F := by
  intro p q G
  have h : |s*q| < s*p := by
    rw [abs_mul,abs_of_pos hs]
    exact mul_lt_mul_of_pos_left (separated hn hL hE hF) hs
  have a : outer n L (s^2*E) (s^2*F) = s*p := by
    have b (x) : chiral n (s^2*x) = s*chiral n x := by
      rw [chiral,show 12*(s^2*x)/n = s^2*(12*x/n) by ring,sqrt_mul (sq_nonneg _),
        sqrt_sq hs.le]
      rfl
    unfold p outer
    rw [b,b]
    ring
  have z := data_eq hn hL hE hF
  have mt : Match L G (s^2*E) (s^2*F) (parameter L (s*p) (s*q)) (momentum L (s*p) (s*q)) := by
    rw [matching hn hL]
    unfold p q
    constructor
    · rw [show parameter L (s*outer n L E F) (s*innerRoot n L E F) =
        s^2 * parameter L (outer n L E F) (innerRoot n L E F) by unfold parameter; ring,z.1]
      unfold massDatum
      ring
    rw [show momentum L (s*outer n L E F) (s*innerRoot n L E F) =
      s^2 * momentum L (outer n L E F) (innerRoot n L E F) by unfold momentum; ring,z.2]
    unfold fluxDatum
    ring
  refine ⟨mt,?_,?_⟩
  · obtain ⟨x,y⟩ := (matching hn hL).mp mt
    intro r
    rw [x,y,horizon hn hL (by positivity) (by positivity),a]
  rw [integrated hL (newton_pos hn hL) h,comparison hn hL hE hF]
  unfold p
  ring

/-- Three spatial dimensions, a nonextremal spherical horizon and a
leading microscopic entropy. The matching protocol is fixed above. -/
theorem black_hole (hn : 0 < n) (hL : 0 < L) (hE : 0 < E) (hF : 0 < F) :
    let G := newton n L
    let p := outer n L E F
    let q := innerRoot n L E F
    let m := parameter L p q
    let e := momentum L p q
    (∀ g, 0 < g → (Calibrated n L g ↔ g = G)) ∧
    Spacetime L (metricFunction L m e) (strength e) (magnetic L) ∧
    Match L G E F m e ∧ |q| < p ∧
    (∀ r, Escapes L m e r ↔ p < r) ∧ (∃! T, Regular L p q T) ∧
    (∀ᶠ z : ℝ in atTop, (window hn (z^2*E) (z^2*F)).Finite ∧
      0 < (window hn (z^2*E) (z^2*F)).ncard) ∧
    Tendsto (fun z : ℝ => spread hn (z^2*E) (z^2*F)) atTop (𝓝 0) ∧
    Tendsto (logCount hn E F) atTop (𝓝 (thermal L G p q)) ∧
    thermal L G p q = area L m e p/(4*G) := by
  intro g a b x y
  have d := data_eq hn hL hE hF
  have hg := newton_pos hn hL
  have h := separated hn hL hE hF
  refine ⟨fun _ hG => calibration hn hL hG,exists_solution hL x y,
    (matching hn hL).mpr d,h,?_,⟨_,(regular_iff h hL).mpr rfl,fun _ ht =>
      (regular_iff h hL).mp ht⟩,populated hn hE hF,(microscopic hn hE hF).1,
    agreement hn hL hg (calibrated hn hL) hE hF,area_law hL hg h⟩
  intro r
  unfold x y a b
  rw [d.1,d.2,horizon hn hL hE hF]

end
end Theory.ThermalSphere
