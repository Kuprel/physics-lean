import Mathlib
import math.Irreducible

/-!
# From continuous kernels to sharp pairs

Two compact tests can shrink at independent rates. The resulting mixed
pairings control uniform errors in positive-time diagonal readings.
-/
namespace Theory.TraceHeat
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped SchwartzMap ContDiff

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

structure Bounded (K : X × X → ℝ) : Prop where
  regular : Continuous K
  bound : ∃ A, ∀ z, ‖K z‖ ≤ A

def pair (K : X × X → ℝ) (f g : 𝓢(X,ℝ)) :=
  ∫ z : X × X, K z * (f z.1 * g z.2)

variable {K : X × X → ℝ}

theorem Bounded.integrable (h : Bounded K) (f g : 𝓢(X,ℝ)) :
    Integrable (fun z : X × X => K z * (f z.1 * g z.2)) := by
  obtain ⟨A,b⟩ := h.bound
  exact (f.integrable.mul_prod g.integrable).bdd_mul h.regular.aestronglyMeasurable
    (ae_of_all _ b)

theorem Bounded.diff (h : Bounded K) (f g : 𝓢(X,ℝ)) :
    pair K (f-g) (f-g) = pair K f f - pair K f g - pair K g f + pair K g g := by
  unfold pair
  rw [← integral_sub,← integral_sub,← integral_add]
  · apply integral_congr_ae
    filter_upwards with z
    change K z * ((f z.1 - g z.1) * (f z.2 - g z.2)) = _
    ring
  all_goals repeat' first | exact h.integrable _ _ | apply Integrable.sub

def bump (x : X) (n : ℕ) : ContDiffBump x :=
  ⟨1/(n+1:ℝ)/2,1/(n+1:ℝ),by positivity,half_lt_self (by positivity)⟩

def probe (x : X) (n : ℕ) : 𝓢(X,ℝ) :=
  ((bump x n).hasCompactSupport_normed (μ := volume)).toSchwartzMap
    (bump x n).contDiff_normed

theorem mass_one (x : X) (n : ℕ) : (∫ z, probe x n z) = 1 :=
  (bump x n).integral_normed

theorem positive (x : X) (n : ℕ) (y : X) : 0 ≤ probe x n y := (bump x n).nonneg_normed y

theorem close {x y : X} {n : ℕ} (p : probe x n y ≠ 0) :
    dist y x < 1/(n+1:ℝ) := by
  change y ∈ Function.support ((bump x n).normed volume) at p
  rw [ContDiffBump.support_normed_eq,Metric.mem_ball] at p
  exact p

theorem mixed (h : Bounded K) (x y : X) :
    Tendsto (fun p : ℕ × ℕ => pair K (probe x p.1) (probe y p.2)) atTop (𝓝 (K (x,y))) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨δ,d,b⟩ := Metric.continuousAt_iff.mp (h.regular.continuousAt (x := (x,y)))
    (ε/2) (half_pos e)
  obtain ⟨N,k⟩ := eventually_atTop.1
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const d)
  filter_upwards [eventually_ge_atTop (N,N)] with p hp
  let w := fun z : X × X => probe x p.1 z.1 * probe y p.2 z.2
  have i : Integrable w := (probe x p.1).integrable.mul_prod (probe y p.2).integrable
  have a : (∫ z, w z) = 1 := by
    change (∫ z, probe x p.1 z.1 * probe y p.2 z.2 ∂volume.prod volume) = 1
    rw [integral_prod_mul,mass_one,mass_one,one_mul]
  have u : (∫ z, ε/2 * w z) = ε/2 := by rw [integral_const_mul,a,mul_one]
  rw [dist_eq_norm,pair,show K (x,y) = ∫ z, K (x,y) * w z by rw [integral_const_mul,a,mul_one],
    ← integral_sub (h.integrable _ _) (i.const_mul _)]
  apply lt_of_le_of_lt _ (half_lt_self e)
  refine le_trans (norm_integral_le_of_norm_le (i.const_mul _) ?_) u.le
  apply ae_of_all
  intro z
  change ‖K z * w z - K (x,y) * w z‖ ≤ ε/2 * w z
  have l : 0 ≤ w z := mul_nonneg (positive _ _ _) (positive _ _ _)
  rw [← sub_mul,norm_mul,Real.norm_of_nonneg l]
  by_cases c : w z = 0
  · rw [c,mul_zero,mul_zero]
  have j := mul_ne_zero_iff.mp c
  refine mul_le_mul_of_nonneg_right (le_of_lt ?_) l
  rw [← dist_eq_norm]
  apply b
  rw [Prod.dist_eq]
  exact max_lt ((close j.1).trans (k _ hp.1)) ((close j.2).trans (k _ hp.2))

set_option maxHeartbeats 600000 in
theorem sharp (h : Bounded K) (x y : X) :
    Tendsto (fun n => pair K (probe x n) (probe y n)) atTop (𝓝 (K (x,y))) := by
  have v : Tendsto (fun n : ℕ => (n,n)) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_id.prodMk tendsto_id
  change Tendsto ((fun p : ℕ × ℕ => pair K (probe x p.1) (probe y p.2)) ∘
    (fun n => (n,n))) atTop (𝓝 (K (x,y)))
  exact (mixed h x y).comp v

end
end Theory.TraceHeat
