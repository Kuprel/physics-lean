import FromAxioms.HallBoundary

/-!
# Integer Hall conductance

Integrate the two derivatives on the cell by Fubini and the fundamental
theorem of calculus. The determinant identity quantizes their difference.
-/
namespace FromAxioms.Hall
noncomputable section
open Set Filter Topology Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate ContDiff Real
open Adiabatic
variable {n : ℕ}
open MeasureTheory

theorem cell_sub {f g : Point → ℂ} (hf : Continuous f) (hg : Continuous g) :
    cellIntegral (fun p => f p - g p) = cellIntegral f - cellIntegral g := by
  have hi {h : Point → ℂ} (hh : Continuous h) (x : ℝ) :
      IntervalIntegrable (fun y => h (x,y)) volume 0 1 :=
    (hh.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have ho {h : Point → ℂ} (hh : Continuous h) :
      IntervalIntegrable (fun x => ∫ y in (0:ℝ)..1, h (x,y)) volume 0 1 :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y => h (x,y)) hh _ _).intervalIntegrable _ _
  unfold cellIntegral
  simp_rw [fun x => intervalIntegral.integral_sub (hi hf x) (hi hg x)]
  exact intervalIntegral.integral_sub (ho hf) (ho hg)

theorem cell_swap {f : Point → ℂ} (hf : Continuous f) :
    cellIntegral f = ∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, f (x,y) := by
  apply intervalIntegral_intervalIntegral_swap (F := fun x y => f (x,y))
  rw [uIoc_of_le zero_le_one]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem dcont {f : Point → ℂ} (hf : ContDiff ℝ 1 f) (v : Point) : Continuous (d f v) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem stokes {A B : Point → ℂ} (ha : ContDiff ℝ 1 A) (hb : ContDiff ℝ 1 B) :
    cellIntegral (fun p => d B ex p - d A ey p) = boundary A B := by
  rw [cell_sub (dcont hb ex) (dcont ha ey),cell_swap (dcont hb ex),boundary]
  have he (y : ℝ) : (∫ x in (0:ℝ)..1, d B ex (x,y)) = B (1,y) - B (0,y) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => B (t,y))
    · intro x _
      exact (hb.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
    · exact ((dcont hb ex).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hv (x : ℝ) : (∫ y in (0:ℝ)..1, d A ey (x,y)) = A (x,1) - A (x,0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => A (x,t))
    · intro y _
      exact (ha.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
    · exact ((dcont ha ey).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  simp only [cellIntegral,he,hv]

theorem cell_congr {f g : Point → ℂ} (he : EqOn f g cell) : cellIntegral f = cellIntegral g := by
  apply intervalIntegral.integral_congr
  intro x hx
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le zero_le_one] at hx hy
  exact he (show (x,y) ∈ cell from ⟨hx,hy⟩)

theorem clipped_edges {P : Point → M n} (hl : Lattice P) : Edges (P ∘ clip) := by
  have h {x : Point} (hx : x ∈ cell) : (P ∘ clip) x = P x :=
    congrArg P (clip_local hx).self_of_nhds
  have ha : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hb : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  exact ⟨fun t ht => (h ⟨ha,ht⟩).trans ((hl.1 t).symm.trans (h ⟨hb,ht⟩).symm),
    fun t ht => (h ⟨ht,ha⟩).trans ((hl.2 t).symm.trans (h ⟨ht,hb⟩).symm)⟩


theorem quantized {P : Point → M n} (hp : ContDiff ℝ 2 P) (hi : ∀ x, P x * P x = P x)
    (hl : Lattice P) : ∃ z : ℤ, chern P = z := by
  obtain ⟨F⟩ := cell_frame hp hi
  have he : cellIntegral (curvature P) = boundary (F.form ex) (F.form ey) := by
    rw [← stokes (F.form_reg ex) (F.form_reg ey)]
    apply cell_congr
    intro p h
    refine Eq.trans ?_ (F.curl (hp.comp clip_reg) p)
    have hq : P ∘ clip =ᶠ[𝓝 p] P :=
      (clip_local h).mono fun x hx => congrArg P hx
    simp only [curvature,d,hq.self_of_nhds,hq.fderiv_eq]
  have hc : Complex.exp (cellIntegral (curvature P)) = 1 := by
    rw [he,F.corners (clipped_edges hl)]
  obtain ⟨z,hz⟩ := Complex.exp_eq_one_iff.mp hc
  refine ⟨z,?_⟩
  rw [chern,hz]
  simp only [Complex.mul_im,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  norm_num

theorem Insulator.integer {H P : Point → M n} (h : Insulator H P) :
    ∃ z : ℤ, conductance H P = z ∧ chern P = z := by
  obtain ⟨z,hz⟩ := quantized h.proj_reg (fun p => (h.isolated p).idem) h.seams
  exact ⟨z,h.tknn.trans hz,hz⟩


end
end FromAxioms.Hall
