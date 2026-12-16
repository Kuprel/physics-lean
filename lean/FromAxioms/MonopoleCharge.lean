import FromAxioms.ChargeTransport
import FromAxioms.Monopole

/-!
# Dirac quantization from two regular gauge patches

On the unit sphere the potentials are g (x dy − y dx)/(σ + z)
with σ = +1 in the north and σ = −1 in the south. Their common
curvature is the radial monopole field. Matching the two holonomies
is equivalent to 2 q g being an integer in units with ℏ = 1.
-/
namespace FromAxioms.ChargedTransport
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff Real
open Complex
open MaxwellPotential

def patch (σ g : ℝ) (x v : Space) := g * (x 0 * v 1 - x 1 * v 0) / (σ + x 2)

theorem patch_regular (σ g : ℝ) {x : Space} (h : σ + x 2 ≠ 0) (v : Space) :
    ContDiffAt ℝ ∞ (fun y => patch σ g y v) x := by
  unfold patch
  fun_prop (disch := assumption)

def azimuth (σ g θ : ℝ) := g * (σ - Real.cos θ)

theorem patch_lat (σ g : ℝ) (p : Plane) :
    patch σ g (sphere.pos p) (sphere.lat p) = 0 := by
  simp only [patch,sphere,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring_nf

theorem patch_lon {σ : ℝ} (hs : σ^2 = 1) (g : ℝ) (p : Plane)
    (h : σ + Real.cos p.1 ≠ 0) :
    patch σ g (sphere.pos p) (sphere.lon p) = azimuth σ g p.1 := by
  simp [patch,sphere,azimuth]
  apply (div_eq_iff h).mpr
  have he : Real.sin p.1 ^ 2 = σ^2 - Real.cos p.1 ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq p.1]
  linear_combination g * Real.sin p.1 ^ 2 * Real.sin_sq_add_cos_sq p.2 + g * he

theorem curvature (σ g : ℝ) (p : Plane) :
    HasDerivAt (azimuth σ g)
      (g * monopole (sphere.pos p) (sphere.lat p) (sphere.lon p)) p.1 := by
  rw [sphere_density]
  simpa [azimuth] using! (((Real.hasDerivAt_cos p.1).const_sub σ).const_mul g)

def parallelCircle (σ g θ : ℝ) (φ : ℝ) :=
  patch σ g (sphere.pos (θ,φ)) (sphere.lon (θ,φ))

theorem circle_const {σ : ℝ} (hs : σ^2 = 1) (g θ : ℝ) (h : σ + Real.cos θ ≠ 0) :
    parallelCircle σ g θ = fun _ => azimuth σ g θ :=
  funext fun φ => patch_lon hs g (θ,φ) h

theorem circle_link {σ : ℝ} (hs : σ^2 = 1) (q g θ : ℝ) (h : σ + Real.cos θ ≠ 0) :
    link q (parallelCircle σ g θ) 0 (2*π) = phase q (2*π * azimuth σ g θ) := by
  rw [circle_const hs g θ h]
  simp [link,intervalIntegral.integral_const]


theorem phase_eq_iff (q x y : ℝ) : phase q x = phase q y ↔
    ∃ n : ℤ, q * (x-y) = n * (2*π) := by
  unfold phase
  rw [Complex.exp_eq_exp_iff_exists_int]
  apply exists_congr
  intro n
  constructor
  · intro h
    have he := congrArg Complex.im h
    simp at he
    linarith
  · intro h
    have he := congrArg Complex.ofReal h
    push_cast at he
    linear_combination I * he

def overlap (θ : ℝ) := 1 + Real.cos θ ≠ 0 ∧ -1 + Real.cos θ ≠ 0

def transition (g φ : ℝ) := 2 * g * φ

theorem patch_change {θ : ℝ} (h : overlap θ) (g φ : ℝ) :
    HasDerivAt (transition g)
      (parallelCircle 1 g θ φ - parallelCircle (-1) g θ φ) φ := by
  rw [circle_const (by norm_num : (1:ℝ)^2 = 1) _ _ h.1,
    circle_const (by norm_num : (-1:ℝ)^2 = 1) _ _ h.2]
  have he : azimuth 1 g θ - azimuth (-1) g θ = 2 * g := by unfold azimuth; ring
  rw [he]
  simpa [transition] using! (hasDerivAt_id' φ).const_mul (2*g)

/-- The phase of transport around any common latitude agrees in both
gauges precisely when the total magnetic flux times q is a multiple of 2π. -/
theorem matching_iff_flux {θ : ℝ} (h : overlap θ) (q g : ℝ) :
    link q (parallelCircle 1 g θ) 0 (2*π) = link q (parallelCircle (-1) g θ) 0 (2*π) ↔
      ∃ n : ℤ, q * (g * MaxwellPotential.flux monopole sphere) = n * (2*π) := by
  rw [circle_link (by norm_num : (1:ℝ)^2 = 1) _ _ _ h.1,
    circle_link (by norm_num : (-1:ℝ)^2 = 1) _ _ _ h.2,phase_eq_iff,magnetic_flux]
  apply exists_congr
  intro n
  unfold azimuth
  ring_nf

theorem quantization {θ : ℝ} (h : overlap θ) (q g : ℝ) :
    link q (parallelCircle 1 g θ) 0 (2*π) = link q (parallelCircle (-1) g θ) 0 (2*π) ↔
      ∃ n : ℤ, 2*q*g = n := by
  rw [matching_iff_flux h,magnetic_flux]
  apply exists_congr
  intro n
  rw [show q*(g*(4*π)) = (2*q*g)*(2*π) by ring]
  exact mul_left_inj' (by positivity : 2*π ≠ 0)


theorem transition_periodic (q g : ℝ) :
    Function.Periodic (fun φ => phase q (transition g φ)) (2*π) ↔ ∃ n : ℤ, 2*q*g = n := by
  have he (φ : ℝ) : phase q (transition g (φ+2*π)) = phase q (transition g φ) ↔
      ∃ n : ℤ, 2*q*g = n := by
    rw [phase_eq_iff,show q*(transition g (φ+2*π) - transition g φ) = 2*q*g*(2*π) by
      unfold transition; ring]
    exact exists_congr fun n => mul_left_inj' (by positivity : 2*π ≠ 0)
  exact ⟨fun h => (he 0).mp (h 0),fun h φ => (he φ).mpr h⟩

theorem single_valued_iff {θ : ℝ} (h : overlap θ) (q g : ℝ) :
    Function.Periodic (fun φ => phase q (transition g φ)) (2*π) ↔
      link q (parallelCircle 1 g θ) 0 (2*π) = link q (parallelCircle (-1) g θ) 0 (2*π) :=
  (transition_periodic q g).trans (quantization h q g).symm

theorem equator (q g : ℝ) :
    link q (parallelCircle 1 g (π/2)) 0 (2*π) =
      link q (parallelCircle (-1) g (π/2)) 0 (2*π) ↔ ∃ n : ℤ, 2*q*g = n :=
  quantization (by simp [overlap]) q g


end
end FromAxioms.ChargedTransport
