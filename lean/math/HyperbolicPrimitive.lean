import math.HyperbolicCommutator

/-!
# Smooth time primitives and zero data on a time slice
-/
namespace Theory.Hyperbolic
noncomputable section
open Retarded Poynting MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

variable {K : Set Space} {f : Scalar} {a : ℝ}

def primitive (a : ℝ) (f : Scalar) : Scalar :=
  fun p => ∫ s in a..p.1, f (s,p.2)

theorem smooth_primitive (hf : ContDiff ℝ ∞ f) (a) : ContDiff ℝ ∞ (primitive a f) := by
  let F : Event × ℝ → ℝ := fun p => f ((p.1.1-a)*p.2+a,p.1.2)
  have hs : ContDiff ℝ ∞ F :=
    hf.comp ((((contDiff_fst.comp contDiff_fst).sub contDiff_const).mul
      contDiff_snd |>.add contDiff_const).prodMk (contDiff_snd.comp contDiff_fst))
  have hi := smooth_integral (μ := volume) (H := F) isOpen_univ
    (isCompact_Icc (a:=(0:ℝ)) (b:=1)) (fun _ _ _ _ => hs.contDiffAt)
  rw [contDiffOn_univ] at hi
  have e : primitive a f = fun p : Event => (p.1 - a) * (∫ s in Icc (0:ℝ) 1, F (p,s)) := by
    funext p
    simpa only [primitive,F,smul_eq_mul,intervalIntegral.integral_of_le zero_le_one,
      integral_Icc_eq_integral_Ioc,mul_zero,zero_add,mul_one,sub_add_cancel] using
      (intervalIntegral.smul_integral_comp_mul_add (fun s => f (s,p.2))
        (a := 0) (b := 1) (p.1-a) a).symm
  rw [e]
  exact (contDiff_fst.sub contDiff_const).mul hi

theorem Localized.integrate (hf : Localized K f) (a) : Localized K (primitive a f) := by
  refine ⟨smooth_primitive hf.smooth a,fun p hp => ?_⟩
  have h (s) : f (s,p.2) = 0 := hf.outside _ hp
  simp [primitive,h]

theorem rate_primitive (hf : ContDiff ℝ ∞ f) (a) :
    dir T (primitive a f) = f := by
  funext ⟨t,x⟩
  have hc : Continuous fun s => f (s,x) :=
    hf.continuous.comp (continuous_id.prodMk continuous_const)
  exact (time_derivative (smooth_primitive hf a) x t).unique
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt)

theorem space_dir (hf : ContDiff ℝ ∞ f) (i : Index) (t x) :
    dir (axis i) f (t,x) = fderiv ℝ (fun y => f (t,y)) x (Pi.single i 1) := by
  have hi : HasFDerivAt (fun z : Space => (t,z)) (ContinuousLinearMap.inr ℝ ℝ Space) x :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hd : HasFDerivAt (fun z => f (t,z)) _ x :=
    ((hf.differentiable (by simp) (t,x)).hasFDerivAt).comp x hi
  rw [hd.fderiv]
  rfl

theorem zero_jets (hf : ContDiff ℝ ∞ f) (h : ∀ x, f (a,x) = 0) (w : Word) (x) :
    jet w f (a,x) = 0 := by
  induction w generalizing x with
  | nil => exact h x
  | cons i w ih =>
    rw [jet_cons,space_dir (smooth_jet hf w)]
    simp [ih]

end
end Theory.Hyperbolic
