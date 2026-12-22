import math.PatchLimit
import math.RegionProducts
import math.ConnectedSpace

/-!
# Controlling unbounded products in the interacting state

Square moments bound the error of clipping a product of signed fields.
The bound is simultaneous over all interaction profiles.
-/
namespace Theory.BulkRotation
open Filter Topology Finset MeasureTheory Real
open QuarticLattice (Site Space law grid spacing)
open BulkDistribution (Plane Test point coord coeff samplePart)

open WindowGeometry (Region radius)
open GreenLimit (Rotation)
open FreeKernel (pull)
open SmearedQuartic (values)
open GaussianVectors (Vec)

open scoped BoundedContinuousFunction
noncomputable section

def clip (K x : ℝ) := max (-K) (min K x)

theorem bounded {K : ℝ} (p : 0 < K) (x : ℝ) : |clip K x| ≤ K :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem error {K : ℝ} (p : 0 < K) (x : ℝ) : K * |x - clip K x| ≤ x^2 := by
  unfold clip
  rcases le_total x (-K) with a|a
  · rw [min_eq_right (by linarith : x ≤ K),max_eq_left a,abs_of_nonpos (sub_nonpos.mpr a)]
    nlinarith [sq_nonneg (x+K)]
  rcases le_total x K with b|b
  · rw [min_eq_right b,max_eq_right a,sub_self,abs_zero,mul_zero]
    exact sq_nonneg _
  rw [min_eq_left b,max_eq_right (by linarith : -K ≤ K),abs_of_nonneg (sub_nonneg.mpr b)]
  nlinarith [sq_nonneg (x-K)]

variable {I : Type} [Fintype I]

def probe {K : ℝ} (p : 0 < K) (s : Finset I) : Vec I →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => clip K (∏ i ∈ s, x i),by unfold clip; fun_prop⟩
    (K + K) (by
      intro x y
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (add_le_add (bounded p _) (bounded p _)))

end
end Theory.BulkRotation

namespace Theory.BulkRotation
open Filter Topology Finset MeasureTheory Real
open QuarticLattice (Site Space law grid spacing)
open BulkDistribution (Plane Test point coord coeff samplePart)

open WindowGeometry (Region radius)
open GreenLimit (Rotation)
open FreeKernel (pull)
open SmearedQuartic (values)
open GaussianVectors (Vec)

open scoped BoundedContinuousFunction
noncomputable section
variable {t : ℝ}

open StableTilt (mean raw Observable Stable)
variable {K : ℝ}

theorem trim {D : Type} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
    {μ : Measure D} [IsProbabilityMeasure μ] {V X : D → ℝ} (h : Stable μ V)
    (p : 0 ≤ t) (a : Observable μ X) (k : 0 < K) :
    K * |mean μ V X t - mean μ V (fun x => clip K (X x)) t| ≤
      mean μ V (fun x => X x^2) t := by
  have q := h.partition p
  have r := h.weighted a p
  have s := h.weighted (a.pow 2) p
  have e : Continuous (fun x => clip K (X x)) := by
    have := a.cont
    unfold clip
    fun_prop
  have d : ∀ᵐ x ∂μ, ‖clip K (X x)‖ ≤ K := Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact bounded k _
  have g := (CappedWeight.integrable h p).bdd_mul e.aestronglyMeasurable d
  rw [mean,mean,mean,← sub_div,abs_div,abs_of_pos q,← mul_div_assoc,div_le_div_iff_of_pos_right q]
  unfold raw
  rw [← integral_sub r g]
  refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs k.le).trans ?_
  rw [← integral_const_mul]
  refine integral_mono ((r.sub' g).abs.const_mul _) s ?_
  intro x
  simp only [← sub_mul,abs_mul,abs_of_pos (exp_pos _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (error k _) (exp_pos _).le

end
end Theory.BulkRotation

namespace Theory.BulkRotation
open Filter Topology Finset MeasureTheory Real
open QuarticLattice (Site Space law grid spacing)
open BulkDistribution (Plane Test point coord coeff samplePart)

open WindowGeometry (Region radius)
open GreenLimit (Rotation)
open FreeKernel (pull)
open SmearedQuartic (values)
open GaussianVectors (Vec)

open scoped BoundedContinuousFunction
noncomputable section

open RegionProducts (every whole)
open GreenLimit (E)
open FreeKernel (plane)
open scoped ContDiff

theorem window {r : ℝ} (h : 0 < r) :
    ∃ φ : Test, HasCompactSupport (fun x => φ x) ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≤ 1) ∧
      ∀ (R : Rotation) {n : ℕ} (i : Site n), radius i ≤ r → pull R φ (point i) = 1 := by
  let b : ContDiffBump (0 : E) := ⟨r,r+1,h,lt_add_one _⟩
  have c := b.hasCompactSupport.comp_homeomorph plane.symm.toHomeomorph
  let φ : Test := c.toSchwartzMap (b.contDiff.comp plane.symm.contDiff)
  refine ⟨φ,c,fun _ => b.nonneg,fun _ => b.le_one,?_⟩
  intro R n i v
  change b (plane.symm (plane (R (plane.symm (point i))))) = 1
  rw [plane.symm_apply_apply]
  apply b.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,R.norm_map]
  refine le_trans ?_ v
  rw [WindowGeometry.radial]
  apply le_of_sq_le_sq _ (by positivity)
  change ‖WithLp.toLp 2 (point i)‖^2 ≤ _
  rw [WithLp.prod_norm_sq_eq_of_L2,Real.norm_eq_abs,Real.norm_eq_abs]
  change |coord i.1| ^ 2 + |coord i.2| ^ 2 ≤ _
  nlinarith [mul_nonneg (abs_nonneg (coord i.1)) (abs_nonneg (coord i.2))]

end
end Theory.BulkRotation

namespace Theory.BulkRotation
open Filter Topology Finset MeasureTheory Real
open QuarticLattice (Site Space law grid spacing)
open BulkDistribution (Plane Test point coord coeff samplePart)

open WindowGeometry (Region radius)
open GreenLimit (Rotation)
open FreeKernel (pull)
open SmearedQuartic (values)
open GaussianVectors (Vec)

open scoped BoundedContinuousFunction
noncomputable section

open RegionProducts (every moment)

def Exhaust (w : ∀ n, Site n → ℝ) :=
  ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, ∀ i, radius i ≤ r → w n i = spacing n^2

theorem everywhere : Exhaust RegionProducts.whole :=
  fun _ _ => Eventually.of_forall fun _ _ _ => rfl

end
end Theory.BulkRotation
