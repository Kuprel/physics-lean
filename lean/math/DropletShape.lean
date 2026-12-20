import math.DropletRegion
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Differentiating a binary droplet through its moving edge

For a continuous test, changing the squared radius by s w(φ) changes
the integral to first order by half the circle integral against w.
The proof uses ordinary two-dimensional Lebesgue area.
-/
namespace Theory.Droplet.Edge
noncomputable section
set_option autoImplicit false
open Real MeasureTheory Metric Set Filter Topology
open scoped Interval

def perturb (w : ℝ → ℝ) (s t : ℝ) := 1+s*w t

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def ray (f : ℂ → E) (u : ℝ → ℝ) (t : ℝ) :=
  ∫ r in (0:ℝ)..√(u t), radial f (r,t)

def change (f : ℂ → E) (w : ℝ → ℝ) (s : ℝ) :=
  ∫ z, ink (perturb w s) z • f z

variable {u w : ℝ → ℝ} {f : ℂ → E}

theorem ray_continuous (h : Continuous u) (c : Continuous f) : Continuous (ray f u) := by
  let g (t r : ℝ) := radial f (√(u t)*r,t)
  have a : Continuous (Function.uncurry g) :=
    (radial_continuous c).comp (((h.sqrt.comp continuous_fst).mul continuous_snd).prodMk continuous_fst)
  have d := continuous_parametric_integral_of_continuous (μ := volume) a
    (isCompact_Icc (a := (0:ℝ)) (b := 1))
  convert h.sqrt.smul d using 1
  funext t
  change ray f u t = √(u t) • (∫ r in Icc (0:ℝ) 1, g t r)
  rw [integral_Icc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  unfold g
  rw [intervalIntegral.smul_integral_comp_mul_left (fun r => radial f (r,t)),mul_zero,mul_one]
  rfl

theorem positive_strip (h : Continuous w) :
    ∃ δ > (0:ℝ), ∀ s ∈ closedBall 0 δ, ∀ t ∈ uIcc (-π) π, 0 < perturb w s t := by
  have c : Continuous (fun p : ℝ × ℝ => perturb w p.1 p.2) :=
    continuous_const.add (continuous_fst.mul (h.comp continuous_snd))
  have d : {(0:ℝ)} ×ˢ uIcc (-π) π ⊆ {p : ℝ × ℝ | 0 < perturb w p.1 p.2} := by
    rintro ⟨s,t⟩ ⟨hs,_⟩
    simp only [mem_singleton_iff] at hs
    simp [hs,perturb]
  obtain ⟨U,T,hu,_,hu₀,ht,k⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_uIcc (isOpen_lt continuous_const c) d
  obtain ⟨δ,e,l⟩ := nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds (hu₀ rfl))
  exact ⟨δ,e,fun s hs t hx => @k (s,t) ⟨l hs,ht hx⟩⟩

def variation (f : ℂ → E) (w : ℝ → ℝ) (s t : ℝ) :=
  (w t/2) • f (Complex.polarCoord.symm (√(perturb w s t),t))

theorem variation_cont (h : Continuous w) (c : Continuous f) :
    Continuous (fun p : ℝ × ℝ => variation f w p.1 p.2) := by
  unfold variation perturb
  simp_rw [Complex.polarCoord_symm_apply]
  exact ((h.comp continuous_snd).div_const _).smul (c.comp (by fun_prop))

variable [CompleteSpace E]

theorem ray_derivative (c : Continuous f) {s t : ℝ} (p : 0 < perturb w s t) :
    HasDerivAt (fun b => ray f (perturb w b) t) (variation f w s t) s := by
  have a : HasDerivAt (fun b => perturb w b t) (w t) s := by
    simpa only [one_mul] using! ((hasDerivAt_id' s).mul_const (w t)).const_add 1
  have b : Continuous (fun r => radial f (r,t)) :=
    (radial_continuous c).comp (continuous_id.prodMk continuous_const)
  apply ((intervalIntegral.integral_hasDerivAt_right (b.intervalIntegrable 0 _)
    b.stronglyMeasurable.stronglyMeasurableAtFilter b.continuousAt).scomp s
      (a.sqrt p.ne')).congr_deriv
  simp only [radial,variation,smul_smul]
  have := sqrt_pos.mpr p
  congr 1
  field_simp

theorem shape (h : Continuous w) (c : Continuous f) :
    HasDerivAt (change f w)
      (∫ t in (-π)..π, (w t/2) • f (Complex.polarCoord.symm (1,t))) 0 := by
  obtain ⟨δ,hδ,p⟩ := positive_strip h
  have d := variation_cont h c
  obtain ⟨C,b⟩ := ((isCompact_closedBall (0:ℝ) δ).prod
    (isCompact_uIcc (a := -π) (b := π))).exists_bound_of_continuousOn d.continuousOn
  have a (s : ℝ) : Continuous (perturb w s) := continuous_const.add (continuous_const.mul h)
  have v : Continuous (variation f w 0) := d.comp (continuous_const.prodMk continuous_id)
  have r := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s => ray f (perturb w s)) (F' := variation f w) (bound := fun _ => C)
    (closedBall_mem_nhds (0:ℝ) hδ)
    (.of_forall fun s => (ray_continuous (a s) c).aestronglyMeasurable)
    ((ray_continuous (a 0) c).intervalIntegrable (μ := volume) (-π) π)
    v.aestronglyMeasurable (ae_of_all _ fun t ht s hs => b (s,t) ⟨hs,uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const
    (ae_of_all _ fun _ ht _ hs => ray_derivative c (p _ hs _ (uIoc_subset_uIcc ht)))
  have e (s : ℝ) : change f w s = ∫ t in (-π)..π, ray f (perturb w s) t :=
    rays (a s) c
  rw [funext e]
  simpa only [variation,perturb,zero_mul,add_zero,sqrt_one] using! r.2

end
end Theory.Droplet.Edge
