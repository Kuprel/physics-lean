import FromAxioms.SpacelikeProjection

/-!
# Resolving the transverse boundary

For a strip of generators with a common affine length, the transverse
term is the derivative of a directed current across the strip. Its
integral is the difference of the two outer face fluxes. Redistribution
in the interior therefore need not vanish or have a fixed sign.
-/

namespace FromAxioms.Spacelike.Sweep
noncomputable section
open Set MeasureTheory NullSlabFlux

private theorem swap {a b c d : ℝ} {f : ℝ → ℝ → ℝ} (h : c ≤ d)
    (hf : Continuous (Function.uncurry f)) :
    (∫ y in Icc a b, ∫ t in c..d, f y t) =
    ∫ t in c..d, ∫ y in Icc a b, f y t := by
  have hi : Integrable (Function.uncurry f)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
    rw [Measure.prod_restrict]
    exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  simp_rw [intervalIntegral.integral_of_le h, ← integral_Icc_eq_integral_Ioc]
  exact integral_integral_swap hi

variable {a b L : ℝ} {D : Sweep (volume.restrict (Icc a b))}

theorem transverse_flux (hab : a ≤ b) (hL : ∀ y, D.L y = L)
    (F : ℝ → Profile) (hf : ∀ y, Continuous (F y))
    (hs : Continuous (fun p : ℝ × ℝ × ℝ => (D.j p.1).side p.2))
    (hd : ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 x, ∀ y ∈ Icc a b,
      HasDerivAt (fun z => F z (t,x)) ((D.j y).side (t,x)) y) :
    D.sideFlux = through (F b) L - through (F a) L := by
  have hlen : 0 ≤ L := (D.length a).le.trans_eq (hL a)
  have hc : Continuous (Function.uncurry
      (fun y x => ∫ t in (0 : ℝ)..x, (D.j y).side (t,x))) := by
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun p : ℝ × ℝ => fun t => (D.j p.1).side (t,p.2))
      (hs.comp (by fun_prop : Continuous (fun q : (ℝ × ℝ) × ℝ => (q.1.1,q.2,q.1.2))))
      continuous_snd
  rw [← through_sub L (hf b) (hf a), sideFlux]
  simp only [hL, through]
  rw [swap hlen hc]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hlen]
  intro x hx
  have hx' : Continuous (Function.uncurry (fun y t => (D.j y).side (t,x))) :=
    hs.comp (by fun_prop : Continuous (fun p : ℝ × ℝ => (p.1,p.2,x)))
  dsimp only
  rw [swap hx.1 hx']
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hx.1]
  intro t ht
  dsimp only
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have ht' : Continuous (fun y => (D.j y).side (t,x)) :=
    hs.comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => F y (t,x)) (by rw [uIcc_of_le hab]; exact hd x hx t ht)
    (ht'.intervalIntegrable _ _)


/-- It suffices to check the outer faces. In particular, periodic
transverse boundary conditions cancel the side term exactly. -/
theorem no_leakage_of_faces (hab : a ≤ b) (hL : ∀ y, D.L y = L)
    (F : ℝ → Profile) (hf : ∀ y, Continuous (F y))
    (hs : Continuous (fun p : ℝ × ℝ × ℝ => (D.j p.1).side p.2))
    (hd : ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 x, ∀ y ∈ Icc a b,
      HasDerivAt (fun z => F z (t,x)) ((D.j y).side (t,x)) y)
    (he : ∀ᵐ y ∂volume.restrict (Icc a b), ∀ t ∈ Icc 0 (D.L y), (D.j y).v (t,D.L y) = 0)
    (hout : ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 x, F b (t,x) ≤ F a (t,x)) :
    D.NoLeakage := by
  refine ⟨(integral_eq_zero_of_ae
    ((D.localLaw.and he).mono fun _ h => h.1.end_closed h.2)).le, ?_⟩
  rw [transverse_flux hab hL F hf hs hd, sub_nonpos, ← sub_nonneg, ← through_sub L (hf a) (hf b)]
  have hlen : 0 ≤ L := (D.length a).le.trans_eq (hL a)
  exact intervalIntegral.integral_nonneg hlen fun x hx =>
    intervalIntegral.integral_nonneg hx.1 fun t ht => sub_nonneg.mpr (hout x hx t ht)

end
end FromAxioms.Spacelike.Sweep
