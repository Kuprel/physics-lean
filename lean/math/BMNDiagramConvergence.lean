import math.BMNDiagramIntegrand
import math.BMNDiagramGraphPolynomial
import math.BMNDiagramCubic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Removing the regulator even when the outer shift varies
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

open Filter Topology Real Set MeasureTheory

def period (r e : ℝ) := ∫ x, density r e x ∂cube

theorem integrable {r e : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (he : e ∈ Icc (0:ℝ) (1/24)) :
    Integrable (density r e) cube :=
  major_integrable.mono' (density_measurable r e).aestronglyMeasurable
    (inside_ae.mono fun _ h => density_bound h hr he)

variable {ρ : ℝ → ℝ}

theorem vanishing (hr : ∀ᶠ e in 𝓝[>] (0:ℝ), ρ e ∈ Icc (0:ℝ) 1) :
    Tendsto (fun e => ρ e*e) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ regulator
  · filter_upwards [hr,self_mem_nhdsWithin] with e h he
    exact mul_nonneg h.1 (show 0 < e from he).le
  filter_upwards [hr,self_mem_nhdsWithin] with e h he
  exact mul_le_of_le_one_left (show 0 < e from he).le h.2

theorem kernel_limit {x : Point} {U F : ℝ} (h : Sector x U F)
    (hr : ∀ᶠ e in 𝓝[>] (0:ℝ), ρ e ∈ Icc (0:ℝ) 1) :
    Tendsto (fun e => kernel (ρ e) e U F) (𝓝[>] 0) (𝓝 (kernel 0 0 U F)) := by
  have v := vanishing hr
  have a := ((regulator.const_mul 4).add v).const_add (-1)
  have b := ((regulator.const_mul 3).add v).const_sub (-1)
  have k := (tendsto_const_nhds.rpow a (Or.inl h.pos.ne')).mul
    (tendsto_const_nhds.rpow b (Or.inl h.forest_pos.ne'))
  simpa only [kernel,add_mul,mul_zero,add_zero] using k

theorem density_limit {x : Point} (h : inside x)
    (hr : ∀ᶠ e in 𝓝[>] (0:ℝ), ρ e ∈ Icc (0:ℝ) 1) :
    Tendsto (fun e => density (ρ e) e x) (𝓝[>] 0) (𝓝 (density 0 0 x)) := by
  have a : Tendsto (fun e => outer (ρ e) e x) (𝓝[>] 0) (𝓝 (outer 0 0 x)) :=
    kernel_limit (outer_sector h) hr
  have b : Tendsto (fun e => central (ρ e) e x) (𝓝[>] 0) (𝓝 (central 0 0 x)) :=
    kernel_limit (central_sector h) hr
  have v := vanishing hr
  have p (t : ℝ) (ht : 0 < t) := tendsto_const_nhds.rpow v (Or.inl ht.ne')
  have u := (((p _ h.1.1).const_add 1).add (p _ h.2.1.1)).add (p _ h.2.2.1.1)
  have w := tendsto_const_nhds.rpow regulator (Or.inl h.2.2.2.1.ne')
  simpa only [density,mul_zero] using ((u.mul w).mul a).add ((p _ h.2.2.2.1).mul b)

theorem period_limit (hr : ∀ᶠ e in 𝓝[>] (0:ℝ), ρ e ∈ Icc (0:ℝ) 1) :
    Tendsto (fun e => period (ρ e) e) (𝓝[>] 0) (𝓝 (period 0 0)) := by
  apply tendsto_integral_filter_of_dominated_convergence major
    (Eventually.of_forall fun e => (density_measurable (ρ e) e).aestronglyMeasurable) _
      major_integrable (inside_ae.mono fun _ h => density_limit h hr)
  filter_upwards [hr,self_mem_nhdsWithin,regulator.eventually (ge_mem_nhds
    (by norm_num : (0:ℝ)<1/24))] with e h u v
  exact inside_ae.mono fun _ a => density_bound a h ⟨(show 0 < e from u).le,v⟩

end
end Theory.PlaneWave.Diagram
