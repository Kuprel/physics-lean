import FromAxioms.SpectralEnergy
import FromAxioms.EuclideanGap

/-!
# Joint spectral support and the resolvent along a line

A bound for the inverse of H − λ gives a forbidden open strip for
every scalar joint momentum measure. The Cayley parametrization makes
the inequality a test on bounded continuous functions.
-/
namespace FromAxioms.AxisSpectrum
open MeasureTheory Complex TranslationAlgebra TranslationCoordinates JointMomentum
open SpinFrame (Four)
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (T : Action E) (L : Parameter)

theorem compare (f g : C(Spectrum T, ℂ))
    (h : ∀ v, ‖calculus T f v‖ ≤ ‖calculus T g v‖) (x : E) :
    ∀ᵐ u ∂compactLaw T x, ‖f u‖ ≤ ‖g u‖ := by
  have e : ∀ v, 0 ≤ (⟪v,calculus T (star g*g - star f*f) v⟫_ℂ).re := by
    intro v
    rw [map_sub,sub_apply,inner_sub_right,sub_re]
    have real (y : E) : (⟪y,y⟫_ℂ).re = ‖y‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) y
    simp only [map_mul,map_star,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,real]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (h v) 2)
  filter_upwards [(SpectralEnergy.test_nonneg (calculus T) (star g*g - star f*f)).mp e x] with u hu
  simp only [ContinuousMap.sub_apply,ContinuousMap.mul_apply,ContinuousMap.star_apply,star_def,
    sub_re,← normSq_eq_conj_mul_self,normSq_eq_norm_sq,ofReal_re] at hu
  exact le_of_sq_le_sq (sub_nonneg.mp hu) (norm_nonneg _)

theorem lower {a : ℝ} (h : EuclideanGap.Resolvent (H T L) a) :
    ∃ C : ℝ, ∀ x, ∀ᵐ p ∂law T x, 1 ≤ C * |L p - a| := by
  obtain ⟨R,_,inv⟩ := h
  have cR : ‖(‖R‖:ℂ)‖ = ‖R‖ := Complex.norm_of_nonneg (norm_nonneg R)
  let g := (‖R‖:ℂ) • (b T L - (a:ℂ) • r T L)
  have m (v : E) : ‖calculus T (r T L) v‖ ≤ ‖calculus T g v‖ := by
    obtain ⟨x,rfl⟩ := StoneCayley.parametrize (Stone.self_adjoint (axis T L)) v
    unfold g
    rw [map_smul,map_sub,map_smul,smul_apply,sub_apply,
      smul_apply,first,second,norm_smul,cR]
    let w : (H T L).graph := ⟨_,(H T L).mem_graph x⟩
    have d := R.le_opNorm (StoneCayley.shift _ (-(a:ℂ)) w)
    rw [inv] at d
    have l : ‖x.val‖ ≤ ‖w‖ := norm_fst_le w.val
    rw [sub_eq_add_neg,← neg_smul]
    exact l.trans d
  refine ⟨‖R‖,fun x => ?_⟩
  have closed : IsClosed {p : Four | (1:ℝ) ≤ ‖R‖ * |L p-a|} :=
    isClosed_le continuous_const (by fun_prop)
  refine (ae_map_iff (JointMomentum.measurable T).aemeasurable closed.measurableSet).mpr ?_
  filter_upwards [regular T x,denominator T x L,compare T _ _ m x] with u v d c
  rw [← SpectralEnergy.linear_frequency T L u v d]
  have e : (frequency T L u : ℂ) = b T L u / r T L u :=
    Complex.conj_eq_iff_re.mp ((model T L).real u d)
  have j : g u = (‖R‖:ℂ)*((↑(frequency T L u-a):ℂ)*r T L u) := by
    simp only [g,ContinuousMap.smul_apply,ContinuousMap.sub_apply,smul_eq_mul,ofReal_sub,
      e,sub_mul,div_mul_cancel₀ _ d]
  rw [j,norm_mul,norm_mul,cR,norm_real,Real.norm_eq_abs,← mul_assoc] at c
  exact le_of_mul_le_mul_right ((one_mul _).le.trans c) (norm_pos_iff.mpr d)

theorem reading (x : E) {p : Four} (h : p ∈ (law T x).support) :
    (L p : ℂ) ∈ EuclideanGap.spectrum (H T L) := by
  intro u
  obtain ⟨C,d⟩ := lower T L u
  have closed : IsClosed {v : Four | (1:ℝ) ≤ C * |L v-L p|} :=
    isClosed_le continuous_const (by fun_prop)
  have e := Measure.support_subset_of_isClosed (μ := law T x) closed (d x) h
  change 1 ≤ C * |L p-L p| at e
  norm_num at e

end
end FromAxioms.AxisSpectrum
