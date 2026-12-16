import FromAxioms.Holography
import FromAxioms.TimelikeFocusing

/-!
# Area of regular horizon cuts

Use oriented Jacobi coordinates on each surviving generator. The horizon
hypotheses used here are twist freedom, nonvanishing transverse Jacobian
and existence for arbitrarily large future affine parameter. A later cut
can be a nonconstant affine graph. New generators have their own measure.
-/
namespace FromAxioms.HorizonCuts
open Set MeasureTheory Raychaudhuri
noncomputable section

abbrev Screen := Matrix (Fin 2) (Fin 2) ℝ

/-- Translate the initial point and rescale expansion to use the 3D comparison. -/
theorem focus (J V K : ℝ → Screen) (a : ℝ) (hn : expansion J V a < 0)
    (jac : ∀ t ∈ Icc a (a + 2/|expansion J V a|), Deviation J V K t)
    (tw : ∀ t ∈ Icc a (a + 2/|expansion J V a|), (deformation J V t).IsSymm)
    (ric : ∀ t ∈ Icc a (a + 2/|expansion J V a|), 0 ≤ (K t).trace) :
    ∃ t ∈ Icc a (a + 2/|expansion J V a|), (J t).det = 0 := by
  by_contra! reg
  let f := fun s => 3/2 * expansion J V (a+s)
  have h : f 0 < 0 := by simp only [f,add_zero]; linarith
  have bound : 3/|f 0| = 2/|expansion J V a| := by
    simp only [f,add_zero,abs_mul,abs_of_pos (show (0:ℝ) < 3/2 by norm_num)]
    field_simp
  have step (s) (hs : s ∈ Icc 0 (3/|f 0|)) :
      HasDerivAt f (deriv f s) s ∧ deriv f s ≤ -(f s ^ 2)/3 := by
    rw [bound] at hs
    have ht : a+s ∈ Icc a (a + 2/|expansion J V a|) :=
      ⟨le_add_of_nonneg_right hs.1, add_le_add_right hs.2 a⟩
    obtain ⟨d,hd,he⟩ := Holography.focusing_inequality J V K _ (jac _ ht) (reg _ ht) (tw _ ht)
    have hf : HasDerivAt f (3/2 * d) s := by
      simpa [f, Function.comp_def] using
        (hd.comp s ((hasDerivAt_id' s).const_add a)).const_mul (3/2 : ℝ)
    rw [hf.deriv]
    refine ⟨hf, ?_⟩
    dsimp only [f]
    linarith [ric _ ht]
  exact TimelikeFocusing.deadline f (deriv f) h
    (fun s hs => (step s hs).1) (fun s hs => (step s hs).2)

structure Generator where
  J : ℝ → Screen
  V : ℝ → Screen
  K : ℝ → Screen
  jac : ∀ t, 0 ≤ t → Deviation J V K t
  regular : ∀ t, 0 ≤ t → 0 < (J t).det
  twistFree : ∀ t, 0 ≤ t → (deformation J V t).IsSymm
  convergence : ∀ t, 0 ≤ t → 0 ≤ (K t).trace

theorem Generator.nonnegative (g : Generator) (a : ℝ) (ha : 0 ≤ a) :
    0 ≤ expansion g.J g.V a := by
  by_contra! hn
  obtain ⟨t,ht,h⟩ := focus g.J g.V g.K a hn
    (fun _ hs => g.jac _ (ha.trans hs.1))
    (fun _ hs => g.twistFree _ (ha.trans hs.1))
    (fun _ hs => g.convergence _ (ha.trans hs.1))
  exact (g.regular t (ha.trans ht.1)).ne' h

theorem Generator.area (g : Generator) :
    MonotoneOn (fun t => (g.J t).det) (Ici 0) := by
  have hd (t) (ht : t ∈ Ici (0:ℝ)) :=
    area_rate g.J g.V t (g.jac t ht).velocity (g.regular t ht).ne'
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
  · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have h := interior_subset ht
    rw [(hd t h).deriv]
    exact mul_nonneg (g.nonnegative t h) (g.regular t h).le

theorem cuts {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (g : X → Generator) (a b : X → ℝ) (newArea : Y → ℝ)
    (ha : ∀ᵐ x ∂μ, 0 ≤ a x) (hab : ∀ᵐ x ∂μ, a x ≤ b x)
    (hi : Integrable (fun x => ((g x).J (a x)).det) μ)
    (hj : Integrable (fun x => ((g x).J (b x)).det) μ)
    (he : ∀ᵐ y ∂ν, 0 ≤ newArea y) (_hnew : Integrable newArea ν) :
    (∫ x, ((g x).J (a x)).det ∂μ) ≤
      (∫ x, ((g x).J (b x)).det ∂μ) + ∫ y, newArea y ∂ν := by
  have h : 0 ≤ ∫ y, newArea y ∂ν := integral_nonneg_of_ae he
  refine (integral_mono_ae hi hj ?_).trans (le_add_of_nonneg_right h)
  filter_upwards [ha,hab] with x hx hle
  exact (g x).area hx (hx.trans hle) hle

end
end FromAxioms.HorizonCuts
