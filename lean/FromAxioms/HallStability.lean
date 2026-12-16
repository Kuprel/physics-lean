import FromAxioms.HallInteger

/-!
# Constancy along a deformation

A C² family of idempotents on the torus has a continuous curvature
integral. Integrality forces that integral to be constant. The smooth
families here need not be orthogonal, which also allows conjugation
by a nearby invertible matrix.
-/
namespace FromAxioms.Hall
noncomputable section
open Set Filter Topology Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate ContDiff Real
open Adiabatic
variable {n : ℕ}
open MeasureTheory

theorem discrete {f : ℝ → ℝ} (hc : Continuous f) (hz : ∀ s, ∃ z : ℤ, f s = z) :
    IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro s
  obtain ⟨z,he⟩ := hz s
  have hin : f s ∈ Ioo (((z-1:ℤ):ℝ)) (((z+1:ℤ):ℝ)) := by
    rw [he]
    constructor <;> exact_mod_cast (by omega : _)
  filter_upwards [hc.continuousAt.eventually (isOpen_Ioo.mem_nhds hin)] with t ht
  obtain ⟨w,hw⟩ := hz t
  have hw' : (w:ℝ) ∈ Ioo (((z-1:ℤ):ℝ)) (((z+1:ℤ):ℝ)) := hw ▸ ht
  have hl := Int.cast_lt.mp hw'.1
  have hr := Int.cast_lt.mp hw'.2
  rw [he,hw,show w = z by omega]

def slice (A : ℝ × Point → M n) (s : ℝ) (p : Point) := A (s,p)

variable {A : ℝ × Point → M n}

theorem slice_reg (h : ContDiff ℝ 2 A) (s : ℝ) : ContDiff ℝ 2 (slice A s) :=
  h.comp (contDiff_const.prodMk contDiff_id)

theorem slice_d (h : ContDiff ℝ 2 A) (v : Point) (p : ℝ × Point) :
    d (slice A p.1) v p.2 = fderiv ℝ A p (0,v) := by
  have hi : HasFDerivAt (fun x : Point => (p.1,x))
      (ContinuousLinearMap.inr ℝ ℝ Point) p.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have he := ((h.differentiable (by decide) _).hasFDerivAt.comp p.2 hi).fderiv
  change fderiv ℝ (slice A p.1) p.2 = _ at he
  rw [d,he]
  rfl

theorem continuous_cell {f : ℝ → Point → ℂ} (hc : Continuous (Function.uncurry f)) :
    Continuous (fun s => cellIntegral (f s)) := by
  have hi : Continuous (fun q : ℝ × ℝ => ∫ y in (0:ℝ)..1, f q.1 (q.2,y)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun q : ℝ × ℝ => fun y => f q.1 (q.2,y))
      (hc.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.1.2,p.2)) by fun_prop)) 0 1
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun s x => ∫ y in (0:ℝ)..1, f s (x,y)) hi 0 1

theorem continuous_chern (h : ContDiff ℝ 2 A) :
    Continuous (fun s => chern (slice A s)) := by
  have hd (v : Point) : Continuous (fun p : ℝ × Point => d (slice A p.1) v p.2) := by
    simp_rw [slice_d h]
    exact (h.continuous_fderiv (by decide)).clm_apply continuous_const
  have hc : Continuous (fun p : ℝ × Point => curvature (slice A p.1) p.2) :=
    (trCL n).continuous.comp (h.continuous.mul (((hd ex).mul (hd ey)).sub ((hd ey).mul (hd ex))))
  have ho := continuous_cell (f := fun s => curvature (slice A s)) hc
  exact (Complex.continuous_im.comp ho).div_const (2*π)

theorem homotopy (h : ContDiff ℝ 2 A) (he : ∀ s p, A (s,p) * A (s,p) = A (s,p))
    (hs : ∀ s, Lattice (slice A s)) (s t : ℝ) :
    chern (slice A s) = chern (slice A t) :=
  (discrete (continuous_chern h) (fun r => quantized (slice_reg h r) (he r) (hs r))
    ).apply_eq_of_preconnectedSpace s t


end
end FromAxioms.Hall
