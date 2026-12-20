import math.GaussianTides
import math.QuadraticWidths

/-!
# Which fixed Fourier samples identify every tidal history?

An exact criterion and a sharp sample count. Failure of separation gives
different smooth, everywhere positive definite forces with identical data
for all real times. The number counts frequencies, not time samples.
-/

namespace Theory.JacobiEvolution
noncomputable section
open Matrix WithLp
open scoped Matrix.Norms.Operator ContDiff InnerProductSpace

variable {m : ℕ} {D : Set (Probe m)}

/-- Injectivity for one launch and the specified set of spatial frequencies. -/
def Identifies [NeZero m] (s : ℝ) (D : Set (Probe m)) : Prop :=
  ∀ F G : Tidal m, (∀ t, ∀ v ∈ D, F.reading s t v = G.reading s t v) → F.K = G.K

private theorem perturb (H : Screen m) (hs : H.IsSymm) :
    ∃ c : ℝ, c ≠ 0 ∧
      ((1/2 : ℝ) • (1 : Screen m) + c • H).PosDef ∧
      (1 - ((1/2 : ℝ) • (1 : Screen m) + c • H)).PosDef := by
  let L : Axis m →L[ℝ] Axis m := H.toEuclideanLin.toContinuousLinearMap
  let c := (2 * (‖L‖ + 1))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have small : c * ‖L‖ < 1/2 := by
    unfold c
    field_simp
    linarith
  have hh : H.IsHermitian := by
    rw [IsHermitian,conjTranspose_eq_transpose_of_trivial,hs.eq]
  have sym := (isHermitian_one (n := Fin m) (α := ℝ)).smul
    (show IsSelfAdjoint (1/2 : ℝ) from star_trivial _)
  have sy := sym.add (hh.smul (show IsSelfAdjoint c from star_trivial _))
  have bound (v : Probe m) (hv : v ≠ 0) :
      |c * (v ⬝ᵥ H *ᵥ v)| < 1/2 * (v ⬝ᵥ v) := by
    let x : Axis m := toLp 2 v
    have h : |v ⬝ᵥ H *ᵥ v| ≤ ‖L‖ * (v ⬝ᵥ v) := by
      calc
        _ = ‖⟪L x,x⟫_ℝ‖ := by
          change _ = ‖⟪H.toEuclideanLin (toLp 2 v),toLp 2 v⟫_ℝ‖
          rw [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, ofLp_toLp, ofLp_toLp,
            star_trivial, Real.norm_eq_abs]
        _ ≤ ‖L x‖ * ‖x‖ := norm_inner_le_norm _ _
        _ ≤ (‖L‖ * ‖x‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (L.le_opNorm x) (norm_nonneg _)
        _ = _ := by
          rw [mul_assoc, ← sq, ← real_inner_self_eq_norm_sq,
            EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [abs_mul, abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left h hc.le).trans_lt (by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right small (by
        simpa only [star_trivial] using dotProduct_star_self_pos_iff.mpr hv))
  refine ⟨c,hc.ne',PosDef.of_dotProduct_mulVec_pos sy ?_,
    PosDef.of_dotProduct_mulVec_pos (isHermitian_one.sub sy) ?_⟩
  all_goals
    intro v hv
    simp only [star_trivial, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec,
      dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul]
    linarith [(abs_lt.mp (bound v hv)).1,(abs_lt.mp (bound v hv)).2]

variable [NeZero m]

/-- Even the complete time record fails. The forces differ at launch, and
both examples are smooth and positive definite at every time. -/
theorem indistinguishable (s : ℝ) (miss : ¬ Separates D) :
    ∃ F G : Tidal m, ContDiff ℝ ∞ F.K ∧ ContDiff ℝ ∞ G.K ∧
      (∀ t, (F.K t).PosDef) ∧ (∀ t, (G.K t).PosDef) ∧ F.K s ≠ G.K s ∧
      ∀ t, ∀ v ∈ D, F.reading s t v = G.reading s t v := by
  unfold Separates at miss
  push Not at miss
  obtain ⟨H, hs, blind, ne⟩ := miss
  obtain ⟨c, hc, pa, qa⟩ := perturb H hs
  let B := (1/2 : ℝ) • (1 : Screen m)
  have pb : B.PosDef := PosDef.one.smul (by norm_num : (0:ℝ) < 1/2)
  have qb : (1 - B).PosDef := by
    rw [show 1 - B = B by unfold B; module]
    exact pb
  refine ⟨QuadraticWidth.field s pa qa, QuadraticWidth.field s pb qb,
    QuadraticWidth.smooth s pa, QuadraticWidth.smooth s pb,
    fun t => QuadraticWidth.force_pos s t pa qa,
    fun t => QuadraticWidth.force_pos s t pb qb, ?_, ?_⟩
  · change QuadraticWidth.K (B + c • H) s s ≠ QuadraticWidth.K B s s
    rw [QuadraticWidth.initial, QuadraticWidth.initial]
    exact fun e => (smul_ne_zero hc ne) (add_left_cancel ((sub_right_inj.mp e).trans (add_zero B).symm))
  · intro t v hv
    rw [Tidal.reading_formula,Tidal.reading_formula,QuadraticWidth.realized,
      QuadraticWidth.realized]
    simp only [QuadraticWidth.Q, B, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      blind v hv, smul_zero, add_zero]

theorem identifies_iff (s : ℝ) : Identifies s D ↔ Separates D := by
  constructor
  · intro h
    by_contra miss
    obtain ⟨F,G,_,_,_,_,ne,e⟩ := indistinguishable s miss
    exact ne (congrFun (h F G e) s)
  · exact fun d F G => F.recovery s G d

end
end Theory.JacobiEvolution
