import FromAxioms.ScaledPreparation

/-!
# A common integrable bound for preparations at arbitrary scales

Test the graph at r with a preparation at s = √r. Below that scale
use the exact preparing operator of the approximant. Above it use
the truncation for the original state at s. Both tests yield the
same bound in terms of the original state alone.
-/
namespace FromAxioms.RelativeGraph
open DoubleCommutant CutEntropy Set Submodule Filter Topology Real MeasureTheory
open scoped InnerProductSpace ClosedSubmodule
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a x y : H} {M : Algebra H} {r : Param}

def root (r : Param) : Param := ⟨√(r:ℝ),sqrt_pos.mpr r.property⟩

theorem root_sq (r : Param) : (root r:ℝ)^2 = (r:ℝ) := sq_sqrt r.property.le

theorem trial_bound (hy : ‖y‖ = 1) (T : M) (a : H) (r : Param) :
    residual M a y r ≤ ‖y-T.val a‖^2 + ‖T.val‖^2/(r:ℝ) := by
  have h := (star T.val).le_opNorm y
  rw [norm_star,hy,mul_one] at h
  exact (minimal T).trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) r.property.le))

theorem two_scales {A : VonNeumannAlgebra H} {n : Param}
    (p : Prepared A.toStarSubalgebra a x y n) (r s : Param) :
    residual A.toStarSubalgebra a y r ≤
      20*error A.toStarSubalgebra a x s + 4*(s:ℝ)/(r:ℝ) := by
  rcases le_total n s with h|h
  · obtain ⟨T,ht,hb⟩ := p.prep
    refine (trial_bound p.unit T a r).trans (add_le_add ?_
      (div_le_div_of_nonneg_right (hb.trans (by gcongr)) r.property.le))
    rw [ht,sub_self,norm_zero,zero_pow (by decide)]
    exact mul_nonneg (by norm_num) err_nn
  obtain ⟨T,ht,hb⟩ := bounded_prep A a x s
  have hs : 0 < (s:ℝ) := s.property
  refine (trial_bound p.unit T a r).trans (add_le_add ?_
    (div_le_div_of_nonneg_right (ht.trans (by linarith)) r.property.le))
  have d := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub y x (T.val a)) 2
  have near := p.near.trans (mul_le_mul_of_nonneg_left (err_anti _ _ _ h) (by norm_num))
  change ‖x-T.val a‖^2 ≤ 2*error A.toStarSubalgebra a x s at hb
  linarith only [d,near,hb,sq_nonneg (‖y-x‖ - ‖x-T.val a‖)]

theorem scaled_bound {A : VonNeumannAlgebra H} {n : Param}
    (p : Prepared A.toStarSubalgebra a x y n) (hx : ‖x‖ = 1) (r : Param) :
    (root r:ℝ) * density A.toStarSubalgebra a y r ≤
      20*density A.toStarSubalgebra a x (root r) + 44/(root r:ℝ)^2 := by
  let s := root r
  have hs : 0 < (s:ℝ) := s.property
  have sr : (s:ℝ)^2 = (r:ℝ) := root_sq _
  have h := two_scales p r s
  unfold error at h
  rw [res_identity p.unit,res_identity hx,show 4*(s:ℝ)/(r:ℝ) = 4/(s:ℝ) by
    rw [← sr];field_simp] at h
  apply le_of_mul_le_mul_left _ hs
  rw [← mul_assoc,← sq,sr,mul_add,mul_div_assoc',show (s:ℝ)*44/(r:ℝ) = 44/(s:ℝ) by
    rw [← sr]; field_simp]
  have t : 1/(1+(s:ℝ)) ≤ 1/(s:ℝ) := one_div_le_one_div_of_le hs (by linarith)
  have hr : 0 < (r:ℝ) := r.property
  change _ ≤ (s:ℝ) * (20 * density A.toStarSubalgebra a x s) + _
  linarith only [h,t,show 0 < 1/(1+(r:ℝ)) by positivity,show 44/(s:ℝ) = 40*(1/(s:ℝ))+4/(s:ℝ) by ring]

def envelope (f : Param → ℝ) (r : Param) :=
  (20*f (root r) + 88*(1+(root r:ℝ)^2)⁻¹)/(root r:ℝ)

theorem domination {A : VonNeumannAlgebra H} {n : Param}
    (p : Prepared A.toStarSubalgebra a x y n) (hx : ‖x‖ = 1)
    (nn : ∀ s, 0 ≤ density A.toStarSubalgebra a x s) (r : Param) :
    density A.toStarSubalgebra a y r ≤ envelope (density A.toStarSubalgebra a x) r := by
  have hs : 0 < (root r:ℝ) := (root r).property
  rw [envelope,le_div_iff₀ hs,mul_comm,← div_eq_mul_inv]
  rcases le_total 1 (root r:ℝ) with h|h
  · refine (scaled_bound p hx r).trans (add_le_add le_rfl ?_)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  have hr : 0 < (r:ℝ) := r.property
  have hd : density A.toStarSubalgebra a y r ≤ 1 := by
    unfold density
    exact (sub_le_self _ (by positivity)).trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have e : 1 ≤ 88/(1+(root r:ℝ)^2) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  exact (mul_le_of_le_one_right hs.le hd).trans (h.trans (e.trans
    (le_add_of_nonneg_left (mul_nonneg (by norm_num) (nn _)))))
end
end FromAxioms.RelativeGraph
