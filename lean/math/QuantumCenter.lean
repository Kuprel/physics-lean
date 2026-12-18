import math.HorizonChannel
import math.KruskalCurvature

/-!
# Information confined to a shrinking sphere

Use the curvature and area of the Schwarzschild solution on its open
Kruskal domain. The entropy budget is a *conditional* comparison with
the area. In particular the geometry alone says nothing about which
ensembles are confined. No state or spacetime point at radius zero
is postulated.
-/

namespace Theory.QuantumCenter
noncomputable section
open Real Filter Topology KruskalRadius KruskalCurvature
open Schwarzschild hiding radius
open MeasureTheory Set Matrix Shannon Holevo QuantumDecoding Spacelike

/-- Entropy in nats. The two positive scales are free real parameters. -/
def budget (G ℏ r : ℝ) := sphereArea r / (4 * (G * ℏ))

theorem formula (G ℏ r : ℝ) : budget G ℏ r = π * r^2 / (G * ℏ) := by
  rw [budget,sphere_area,mul_assoc, mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)]

variable {G ℏ r R : ℝ} {z : Plane}

theorem curvature_product (hR : 0 < R) (hz : z ∈ region) :
    (budget G ℏ (radius R z))^3 * (tidal R z)^2 = π^3 * R^2 / (G * ℏ)^3 := by
  have hr : 0 < radius R z := mul_pos hR (positive hz)
  rw [formula,tidal_eq hR hz,div_pow,div_pow,div_mul_div_comm,mul_pow,← pow_mul,← pow_mul]
  rw [show (2:ℕ)*3 = 3*2 by decide,mul_right_comm,
      mul_div_mul_right _ _ (pow_ne_zero _ hr.ne')]

section Geometry

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {D : Sweep μ}
  {C : Cones X} {s : X → Set ℝ}

/-- Sufficient geometric conditions. The sphere area is that of the
initial cut. The sheet can stop with a nonzero terminal area. -/
theorem swept_budget (sphere : D.boundaryArea = sphereArea r)
    (cover : C.Covers D.L s)
    (finite : Integrable (fun y => (D.j y).onSlice (s y)) μ) (closed : D.NoLeakage)
    (hg : 0 < G) (hh : 0 < ℏ) (optics : ∀ᵐ y ∂μ, (D.B y).Conditions G ℏ (D.L y))
    (last : Integrable (fun y => (D.B y).area (D.L y)) μ) :
    D.regionEntropy s ≤ budget G ℏ r := by
  rw [budget,← sphere]
  exact region_limit cover finite closed hg hh optics last

/-- A quantitative alternative to confinement. Recovering a given
amount requires at least this much signed outward boundary flux. -/
theorem outward {b : ℝ} (stored : b ≤ D.regionEntropy s)
    (sphere : D.boundaryArea = sphereArea r) (cover : C.Covers D.L s)
    (finite : Integrable (fun y => (D.j y).onSlice (s y)) μ)
    (hg : 0 < G) (hh : 0 < ℏ) (optics : ∀ᵐ y ∂μ, (D.B y).Conditions G ℏ (D.L y))
    (last : Integrable (fun y => (D.B y).area (D.L y)) μ) :
    b - budget G ℏ r ≤ D.endFlux + D.sideFlux := by
  have nonneg : 0 ≤ D.finalArea :=
    integral_nonneg_of_ae (optics.mono fun y h => AreaCapacity.final_area_nonneg h (D.length y))
  have h := D.projection_with_boundary cover finite hg hh optics last
  have e := div_le_div_of_nonneg_right (sub_le_self D.boundaryArea nonneg)
    (show 0 ≤ 4 * (G * ℏ) by positivity)
  rw [budget,← sphere]
  linarith only [stored,h,e,D.production_nonneg]

end Geometry

section Channels

variable {I Y N M J : Type*} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
  [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] [Fintype J]
  {ρ : I → Matrix N N ℂ} {K : J → Matrix M N ℂ} {E : Y → Matrix M M ℂ}

/-- Sharp minimum area for a noiseless, equiprobable binary message. -/
theorem minimum_area (c : Code (Fano.uniform I) ρ) (q : Reader K E) (guess : Y → I)
    (two : 2 ≤ Fintype.card I) (ok : Fano.error (Fano.uniform I) (law ρ K E) guess = 0)
    (hg : 0 < G) (hh : 0 < ℏ)
    (fit : vonNeumann 1 (average (Fano.uniform I) ρ) ≤ budget G ℏ r) :
    4 * (G * ℏ) * log 2 ≤ sphereArea r := by
  exact (le_div_iff₀' (by positivity : 0 < 4 * (G * ℏ))).mp
    ((bit_cost c q guess two ok).trans fit)

theorem bit_curvature (c : Code (Fano.uniform I) ρ) (q : Reader K E) (guess : Y → I)
    (two : 2 ≤ Fintype.card I) (ok : Fano.error (Fano.uniform I) (law ρ K E) guess = 0)
    (hR : 0 < R) (hz : z ∈ region)
    (fit : vonNeumann 1 (average (Fano.uniform I) ρ) ≤ budget G ℏ (radius R z)) :
    (log 2)^3 * (tidal R z)^2 ≤ π^3 * R^2 / (G * ℏ)^3 := by
  rw [← curvature_product hR hz]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (log_nonneg (by norm_num))
    ((bit_cost c q guess two ok).trans fit) 3) (sq_nonneg _)

end Channels

variable {ι : Type*} {l : Filter ι} {p : ι → Plane}

theorem vanishing (G ℏ R : ℝ) (hd : ∀ᶠ i in l, p i ∈ region)
    (ht : Tendsto (fun i => (p i).1 * (p i).2) l (𝓝 1)) :
    Tendsto (fun i => budget G ℏ (radius R (p i))) l (𝓝 0) := by
  have h := ((tendsto_nhdsWithin_iff.mp (center hd ht)).1.const_mul R).pow 2
  simp only [formula,radius]
  simpa using (h.const_mul π).div_const (G * ℏ)

/-- The cutoff is independent of alphabet, Hilbert spaces, noise,
measurement and decoder. All can be chosen afresh after each cut. -/
theorem shrinking (G ℏ : ℝ) (hR : 0 < R) (hd : ∀ᶠ i in l, p i ∈ region)
    (ht : Tendsto (fun i => (p i).1 * (p i).2) l (𝓝 1)) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun i => tidal R (p i)) l atTop ∧
    ∀ᶠ i in l, ∀ {I Y N M J : Type*} [Fintype I] [DecidableEq I] [Fintype Y]
      [DecidableEq Y] [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] [Fintype J]
      {ρ : I → Matrix N N ℂ} {K : J → Matrix M N ℂ} {E : Y → Matrix M M ℂ},
      Code (Fano.uniform I) ρ → Reader K E → ∀ guess : Y → I,
      vonNeumann 1 (average (Fano.uniform I) ρ) ≤ budget G ℏ (radius R (p i)) →
      (2 ≤ Fintype.card I → Fano.error (Fano.uniform I) (law ρ K E) guess ≠ 0) ∧
      |(1 - Fano.error (Fano.uniform I) (law ρ K E) guess) - 1 / (Fintype.card I : ℝ)| < ε := by
  have hv := vanishing G ℏ R hd ht
  refine ⟨blowup hR hd ht,?_⟩
  filter_upwards [hv.eventually (gt_mem_nhds (log_pos (by norm_num : (1:ℝ) < 2))),
    hv.eventually (gt_mem_nhds (by positivity : 0 < 2 * ε^2))] with i hb he'
  intro I Y N M J _ _ _ _ _ _ _ _ _ ρ K E c q guess fit
  refine ⟨fun two ok => (not_le.mpr hb) ((bit_cost c q guess two ok).trans fit),?_⟩
  have h := ((uniform_cost c q guess).trans fit).trans_lt he'
  exact lt_of_pow_lt_pow_left₀ 2 he.le (by
    rw [sq_abs]
    exact lt_of_mul_lt_mul_left h (by norm_num))

end
end Theory.QuantumCenter
