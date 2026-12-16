import FromAxioms.ResetOptics

/-!
# A uniform weak-field regime

Choose the mode first. For this fixed mode all three quantities in
the weak-field estimate are bounded on the closed interval, including
near the final cut where the mode changes most rapidly.
-/
namespace FromAxioms.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
open NullSlab

def size (G ℏ R s : ℝ) :=
  let P := solution G ℏ R
  |8*π*G*P.T s| + |P.θ s| + |1-P.A s|

theorem scaling {G : ℝ} (hg : 0 < G) (ℏ R s : ℝ) :
    size G ℏ R s = G * size 1 ℏ R s := by
  simp only [size,solution,sub_sub_cancel,abs_mul,abs_neg,abs_of_pos hg,abs_one]
  ring

theorem weak {ℏ R η : ℝ} (hh : 0 < ℏ) (hr : 0 < R) (he : 0 < η) :
    ∃ G : ℝ, 0 < G ∧ ∀ s ∈ Icc (0:ℝ) 1, size G ℏ R s < η ∧ 0 < (solution G ℏ R).A s := by
  have hf := focus one_pos hh hr
  have hθ : ContinuousOn (solution 1 ℏ R).θ (Icc (0:ℝ) 1) := fun s hs =>
    (hf.ray s hs).continuousAt.continuousWithinAt
  have ha : ContinuousOn (solution 1 ℏ R).A (Icc (0:ℝ) 1) := fun s hs =>
    (hf.area s hs).continuousAt.continuousWithinAt
  have hc : ContinuousOn (size 1 ℏ R) (Icc (0:ℝ) 1) :=
    ((continuousOn_const.mul (T_cont 1 ℏ hr)).abs.add hθ.abs).add
      (continuousOn_const.sub ha).abs
  obtain ⟨C,hc'⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨G,hg,hG⟩ := exists_between (show 0 < min η 1 / (1+|C|) by positivity)
  refine ⟨G,hg,fun s hs => ?_⟩
  have h : size G ℏ R s < min η 1 := by
    rw [scaling hg]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hg.le)
      ((lt_div_iff₀ (by positivity : 0 < 1+|C|)).mp hG)
    have hi := hc' s hs
    rw [Real.norm_eq_abs] at hi
    linarith [le_abs_self (size 1 ℏ R s),le_abs_self C]
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  refine ⟨h₁,?_⟩
  simp only [size] at h₂
  linarith [le_abs_self (1-(solution G ℏ R).A s),
    abs_nonneg (8*π*G*(solution G ℏ R).T s),abs_nonneg ((solution G ℏ R).θ s)]


theorem flux_mid (R : ℝ) : 0 < flux R (1/2) := by
  apply div_pos _ mass_pos
  apply intervalIntegral.integral_pos zero_lt_one
  · exact (section_cont R _).continuousOn
  · exact fun w hw => (limits R (by norm_num : (1/2:ℝ) ∈ Icc 0 1) (Ioc_subset_Icc_self hw)).1
  · refine ⟨1/2,by norm_num,?_⟩
    norm_num [integrand,quotient,atten_zero]
    positivity

theorem cost_pos {G ℏ R : ℝ} (hg : 0 < G) (hh : 0 < ℏ) (hr : 0 < R) :
    0 < bill G ℏ R := by
  let f := source R ℏ
  have hc : Continuous f := source_cont hr ℏ
  have hc' : Continuous (fun v => x R v * f v) := (x_cont R).mul hc
  have hm : StrictMono (x R) := strictMono_of_deriv_pos fun v => by
    rw [(x_rate R v).deriv]
    exact positive hr v
  have h : 0 < ∫ v in (0:ℝ)..1, f v - x R v*f v := by
    apply intervalIntegral.integral_pos zero_lt_one
    · exact (hc.sub hc').continuousOn
    · intro v hv
      have ha := hm.monotone hv.2
      rw [(ends hr).2] at ha
      exact sub_nonneg.mpr (mul_le_of_le_one_left (div_nonneg
        (mul_nonneg hh.le (flux_bounds R (Ioc_subset_Icc_self hv)).1) (positive hr _).le) ha)
    · refine ⟨1/2,by norm_num,?_⟩
      have ha := hm (show (1/2:ℝ) < 1 by norm_num)
      rw [(ends hr).2] at ha
      exact sub_pos.mpr (mul_lt_of_lt_one_left (div_pos
        (mul_pos hh (flux_mid R)) (positive hr _)) ha)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _)] at h
  have he := chart_x hr 1
  rw [(ends hr).2] at he
  rw [bill,(initial G ℏ hr).1]
  simp only [solution,integrated,he,one_mul,sub_sub_cancel]
  exact div_pos (mul_pos (by positivity) h) (by positivity)


end
end FromAxioms.LocalReset
