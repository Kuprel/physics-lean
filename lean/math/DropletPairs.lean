import math.OccupationContinuity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Finite total variation on the completed particle space

Pass a uniform L¹ bound from polynomial vectors to arbitrary states,
first on compact balls and then on the entire plane. This makes the
horizontal derivatives available even away from the polynomial core.
-/
namespace Theory.Droplet.Multipole
noncomputable section
set_option autoImplicit false
open MeasureTheory MatrixOscillator Real Filter Topology CompletedFock
open scoped InnerProductSpace

variable {n : ℕ}

def pair (u v : ParticleSpace n) (z : ℂ) := ⟪u,particleOccupation n z v⟫_ℂ

theorem pair_continuous (u v : ParticleSpace n) : Continuous (pair u v) :=
  continuous_const.inner ((continuous_particle n).clm_apply continuous_const)

theorem pair_bound (u v : ParticleSpace n) (z : ℂ) : ‖pair u v z‖ ≤ ‖u‖ * ‖v‖ := by
  apply le_trans (norm_inner_le_norm _ _)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa using (particleOccupation n z).le_of_opNorm_le (particle_valid n z).contraction v

theorem ball_continuous (r : ℝ) :
    Continuous (fun x : ParticleSpace n × ParticleSpace n =>
      ∫ z in Metric.closedBall (0:ℂ) r, ‖pair x.1 x.2 z‖) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have b : Continuous (fun y : ParticleSpace n × ParticleSpace n => ‖y.1‖ * ‖y.2‖) := by fun_prop
  refine continuousAt_of_dominated (x₀ := x)
    (μ := volume.restrict (Metric.closedBall (0:ℂ) r))
    (F := fun (y : ParticleSpace n × ParticleSpace n) z => ‖pair y.1 y.2 z‖)
    (bound := fun _ => ‖x.1‖ * ‖x.2‖ + 1)
    (.of_forall fun y => (pair_continuous y.1 y.2).norm.aestronglyMeasurable)
    ?_ (integrableOn_const (isCompact_closedBall (0:ℂ) r).measure_ne_top) ?_
  swap
  · refine ae_of_all _ fun z => ?_
    unfold pair
    fun_prop
  filter_upwards [(b.continuousAt (x := x)).eventually
    (gt_mem_nhds (lt_add_one (‖x.1‖ * ‖x.2‖)))] with y hy
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (pair_bound _ _ _).trans (le_of_lt hy)

theorem core_mass (p q : relative n) :
    (∫ z, ‖pair (particleVector n p) (particleVector n q) z‖) ≤
      π * n * (‖particleVector n p‖^2 + ‖particleVector n q‖^2) := by
  have h := Husimi.integrable (orbital p)
  have g := Husimi.integrable (orbital q)
  simp only [pair,particle_read,particleSymbol]
  rw [mul_add,← show (∫ z, Husimi.density (orbital p) z) =
      π*n*‖particleVector n p‖^2 by rw [Husimi.mass,Fintype.card_fin,orbital_embed]; rfl,
    ← show (∫ z, Husimi.density (orbital q) z) =
      π*n*‖particleVector n q‖^2 by rw [Husimi.mass,Fintype.card_fin,orbital_embed]; rfl,
    ← integral_add h g]
  refine integral_mono (Husimi.symbol_integrable _ _).norm (h.add g) fun z => ?_
  have u := Husimi.nonneg (orbital p) z
  have v := Husimi.nonneg (orbital q) z
  apply le_of_sq_le_sq _ (add_nonneg u v)
  exact (Husimi.pairing_sq _ _ z).trans (by nlinarith [mul_nonneg u v])

theorem ball_mass (u v : ParticleSpace n) (r : ℝ) :
    (∫ z in Metric.closedBall (0:ℂ) r, ‖pair u v z‖) ≤ π*n*(‖u‖^2+‖v‖^2) := by
  have h := ball_continuous (n := n) r
  refine (particle_dense n).induction_on₂ (isClosed_le h (by fun_prop)) ?_ u v
  intro p q
  have e : Integrable (pair (particleVector n p) (particleVector n q)) := by
    unfold pair
    simp only [particle_read,particleSymbol]
    exact Husimi.symbol_integrable _ _
  exact (setIntegral_le_integral e.norm (ae_of_all _ fun _ => norm_nonneg _)).trans
    (core_mass p q)

theorem pair_integrable (u v : ParticleSpace n) : Integrable (pair u v) :=
  (aecover_closedBall (x := (0:ℂ)) (tendsto_id (x := (atTop : Filter ℝ)))).integrable_of_integral_norm_bounded
    (π*n*(‖u‖^2+‖v‖^2))
    (fun r => (pair_continuous u v).continuousOn.integrableOn_compact (isCompact_closedBall _ r))
    (.of_forall (ball_mass u v))

end
end Theory.Droplet.Multipole
