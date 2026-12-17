import FromAxioms.SpectralPhases
import FromAxioms.StripKernel

/-!
# Bounded spectral windows

Where the frequency agrees with a bounded continuous function q,
the possibly unbounded generator has the same orbits as q.  The
latter have an operator-norm holomorphic continuation.
-/
namespace FromAxioms.SpectralPhases
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Real Topology FourierTransform

open StripIntegral
open scoped InnerProductSpace ComplexConjugate

variable {X H : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Φ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))

variable (p : Frequency X)

/-- The phase limit, with a continuous spectral cutoff on the input. -/
theorem localized (t : ℝ) (x : H) (f g : C(X,ℂ))
    (h : ∀ z, g z = wave (p.f z) t * f z) :
    (flow Φ p).U t (Φ f x) = Φ g x := by
  let r (n : ℕ) := phase p n t * f - g
  have e : Tendsto (fun n => ∫ z, ‖r n z‖^2 ∂VectorMeasure.law Φ x)
      atTop (𝓝 (∫ _ : X, (0:ℝ) ∂VectorMeasure.law Φ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (‖f‖+‖g‖)^2)
      (.of_forall fun n => ((r n).continuous.norm.pow 2).aestronglyMeasurable)
      (.of_forall fun n => ae_of_all _ fun z => ?_) (integrable_const _) ?_
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _)
      change ‖phase p n t z * f z - g z‖ ≤ _
      apply (norm_sub_le _ _).trans
      rw [norm_mul,show ‖phase p n t z‖ = 1 from modulus _ _,one_mul]
      exact add_le_add (f.norm_coe_le_norm z) (g.norm_coe_le_norm z)
    refine ae_of_all _ fun z => ?_
    simpa only [← h z,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using!
      ((((phase_limit p z t).mul_const (f z)).sub_const (g z)).norm.pow 2)
  simp only [integral_zero,← square,r,map_sub,map_mul,sub_apply,mul_apply_eq_comp,
    ← dist_eq_norm] at e
  have j := (limit Φ p t (Φ f x)).dist (tendsto_const_nhds (x := Φ g x))
  exact dist_eq_zero.mp (tendsto_nhds_unique j
    (by simpa only [Real.sqrt_sq dist_nonneg,Real.sqrt_zero] using e.sqrt))

variable (q : C(X,ℝ))

def continuation (z : ℂ) : C(X,ℂ) :=
  NormedSpace.exp (z • (⟨fun w => ↑(q w),continuous_ofReal.comp q.continuous⟩ : C(X,ℂ)))

theorem continuation_apply (z : ℂ) (w : X) :
    continuation q z w = exp (z * ↑(q w)) := by
  let ev := ContinuousMap.evalStarAlgHom ℂ ℂ w
  have e : Continuous ev := continuous_eval_const _
  exact (NormedSpace.map_exp ev e (z • (⟨fun w => ↑(q w),
    continuous_ofReal.comp q.continuous⟩ : C(X,ℂ)))).trans (congrFun Complex.exp_eq_exp_ℂ _).symm

def run (z : ℂ) := Φ (continuation q z)

theorem run_zero : run Φ q 0 = 1 := by simp [run,continuation]

theorem run_add (z w : ℂ) : run Φ q (z+w) = run Φ q z * run Φ q w := by
  unfold run
  rw [← map_mul]
  congr 1
  ext x : 1
  simp only [ContinuousMap.mul_apply,continuation_apply,add_mul,exp_add]

theorem run_star (z : ℂ) : star (run Φ q z) = run Φ q (conj z) := by
  unfold run
  rw [← map_star]
  congr 1
  ext x : 1
  simp [continuation_apply,star_def,← exp_conj]

def asLinear (d : Continuous Φ) : C(X,ℂ) →L[ℂ] (H →L[ℂ] H) where
  toFun := Φ
  map_add' := map_add Φ
  map_smul' := fun c x => by rw [map_smul,RingHom.id_apply]
  cont := d

theorem run_diff (d : Continuous Φ) : Differentiable ℂ (run Φ q) :=
  (asLinear Φ d).differentiable.comp (differentiable_exp_smul_const ℂ
    (⟨fun w => ↑(q w),continuous_ofReal.comp q.continuous⟩ : C(X,ℂ)))

theorem run_bound (d : Continuous Φ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, |z.re| ≤ 1 → ‖run Φ q z‖ ≤ A := by
  refine ⟨‖asLinear Φ d‖ * Real.exp ‖q‖,by positivity,fun z hz =>
    ((asLinear Φ d).le_opNorm (continuation q z)).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))⟩
  apply ((continuation q z).norm_le (Real.exp_pos _).le).mpr
  intro w
  rw [continuation_apply,norm_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,
    Real.exp_le_exp]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact (mul_le_mul hz (show |q w| ≤ ‖q‖ from q.norm_coe_le_norm w)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem run_time {f : C(X,ℂ)} (h : ∀ w, f w ≠ 0 → q w = p.f w)
    (x : H) (t : ℝ) : (flow Φ p).U t (Φ f x) = run Φ q (axis t) (Φ f x) := by
  rw [run,← mul_apply_eq_comp,← map_mul]
  apply localized
  intro w
  rw [ContinuousMap.mul_apply,continuation_apply]
  by_cases he : f w = 0
  · rw [he,mul_zero,mul_zero]
  rw [h w he,wave,axis,ofReal_mul]
  congr 2
  ring

end
end FromAxioms.SpectralPhases
