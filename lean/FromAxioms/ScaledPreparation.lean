import FromAxioms.GraphResidual

/-!
# Unit-vector preparations at increasing scales

The norm bound on the preparing operator may diverge along the sequence.
The approximation error is controlled by the original vector's graph
residual at the same scale.
-/
namespace FromAxioms.RelativeGraph
open DoubleCommutant CutEntropy Set Submodule Filter Topology Real MeasureTheory
open scoped InnerProductSpace ClosedSubmodule
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a x y : H} {M : Algebra H} {r : Param}

structure Prepared (M : Algebra H) (a x y : H) (n : Param) : Prop where
  unit : ‖y‖ = 1
  prep : ∃ T : M, y = T.val a ∧ ‖T.val‖^2 ≤ 4*(n:ℝ)
  near : ‖y-x‖^2 ≤ 8*error M a x n

omit [CompleteSpace H] in
theorem normalize_near (hx : ‖x‖ = 1) {z : H} (hz : 0 < ‖z‖) :
    ‖‖z‖⁻¹ • z - x‖ ≤ 2*‖x-z‖ := by
  have h : ‖‖z‖⁻¹ • z - z‖ = |‖x‖-‖z‖| := by
    rw [hx,show ‖z‖⁻¹ • z - z = (‖z‖⁻¹ - (1:ℝ)) • z by rw [sub_smul,one_smul],
      norm_smul,Real.norm_eq_abs,← show |(‖z‖⁻¹-1)*‖z‖| = |‖z‖⁻¹-1| * ‖z‖ by
        rw [abs_mul,abs_of_nonneg hz.le],
      sub_mul,inv_mul_cancel₀ hz.ne',one_mul]
  have e := norm_sub_le_norm_sub_add_norm_sub (‖z‖⁻¹ • z) z x
  rw [h,norm_sub_rev z x] at e
  linarith [abs_norm_sub_norm_le x z]

theorem prepare_scale (M : VonNeumannAlgebra H) (hx : ‖x‖ = 1)
    (he : error M.toStarSubalgebra a x r < 1/8) :
    ∃ y, Prepared M.toStarSubalgebra a x y r := by
  obtain ⟨T,ht,hz⟩ := bounded_prep M a x r
  let z := T.val a
  change ‖x-z‖^2 ≤ 2*error M.toStarSubalgebra a x r at hz
  have h : 1/2 ≤ ‖z‖ := by nlinarith [norm_sub_norm_le x z]
  have hp : 0 < ‖z‖ := by linarith
  refine ⟨‖z‖⁻¹ • z,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne']
  · refine ⟨⟨(↑(‖z‖⁻¹) : ℂ) • T.val,
      M.toStarSubalgebra.toSubalgebra.toSubmodule.smul_mem _ T.property⟩,?_,?_⟩
    · change _ = (↑(‖z‖⁻¹) : ℂ) • z
      rw [Complex.coe_smul]
    change ‖(↑(‖z‖⁻¹) : ℂ) • T.val‖^2 ≤ _
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr hp).le,mul_pow]
    have hi : ‖z‖⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hp];linarith
    exact mul_le_mul (by nlinarith [inv_nonneg.mpr hp.le]) ht (sq_nonneg _) (by norm_num)
  have e := pow_le_pow_left₀ (norm_nonneg _) (normalize_near hx hp) 2
  linarith only [e,hz]

abbrev States (H : Type*) [NormedAddCommGroup H] := {x : H // ‖x‖ = 1}

theorem prepare_sequence (M : VonNeumannAlgebra H) (cyc : Cyclic M.toStarSubalgebra a)
    (x : States H) :
    ∃ y : ℕ → States H, Tendsto y atTop (𝓝 x) ∧
      ∀ k, ∃ r, Prepared M.toStarSubalgebra a x.val (y k).val r := by
  have e := err_vanish cyc x.val
  obtain ⟨N,hN⟩ := eventually_atTop.1 (e.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num)))
  choose y hy using fun k => prepare_scale M x.property (hN (k+N) (Nat.le_add_left _ _))
  refine ⟨fun k => ⟨y k,(hy k).unit⟩,tendsto_subtype_rng.mpr ?_,fun k => ⟨_,hy k⟩⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have u := ((e.comp (tendsto_add_atTop_nat N)).const_mul 8).sqrt
  rw [mul_zero,sqrt_zero] at u
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => Real.le_sqrt_of_sq_le (hy k).near) u
end
end FromAxioms.RelativeGraph
