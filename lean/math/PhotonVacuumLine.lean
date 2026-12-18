import math.PhotonCluster
import math.WightmanMixing
import math.JointSlice

/-!
# The vacuum is the only sharp translation mode of the free Maxwell field

The probability of any exact reading of a nonzero linear functional of
four-momentum is zero, except for the vacuum weight at zero. This is a
statement about atoms. It does not open a gap above the vacuum.
-/
namespace Theory.MaxwellReadings.Radiation
noncomputable section
open Filter Topology MeasureTheory WightmanDomain TranslationAlgebra JointMomentum
open scoped InnerProductSpace

abbrev ground := (Ω space).val

theorem mixing {L : Parameter} (hL : L ≠ 0) (x y : space.F) :
    Tendsto (fun n : ℕ => ⟪x,(axis evolution L).U n y⟫_ℂ) atTop
      (𝓝 (⟪x,ground⟫_ℂ * ⟪ground,y⟫_ℂ)) :=
  translation.mixing (clustering hL) x y

theorem unique_ray {L : Parameter} (hL : L ≠ 0) (x : space.F)
    (ray : ∀ n : ℕ, ∃ c : ℂ, (axis evolution L).U n x = c • x) :
    x = ⟪ground,x⟫_ℂ • ground :=
  translation.invariant_ray (clustering hL) x ray

theorem vacuum_law : law evolution ground = Measure.dirac 0 := by
  symm
  apply JointMomentum.unique
  intro L
  have e : evolution.U L ground = ground := translation.vacuum (.ofAdd L)
  rw [e,normalized,charFunDual_dirac]
  simp

theorem exact_reading {L : Parameter} (hL : L ≠ 0) (s : ℝ) (x : space.F) :
    (law evolution x).real {p | L p = s} = if s = 0 then ‖⟪ground,x⟫_ℂ‖^2 else 0 := by
  let Q := P evolution (level L s)
  have ray (y : space.F) : Q y = ⟪ground,Q y⟫_ℂ • ground :=
    unique_ray hL _ fun n => ⟨_,slice evolution L s y (-(n : ℝ))⟩
  have size : ‖ground‖^2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),normalized]
    rfl
  have weight (y : space.F) :
      (law evolution y).real {p | L p = s} = ‖⟪ground,Q y⟫_ℂ‖^2 := by
    have e : ‖Q y‖^2 = (law evolution y).real {p | L p = s} :=
      MomentumProjection.sq_norm (data evolution) (level L s) y
    rw [← e]
    conv_lhs => rw [ray y,norm_smul,mul_pow,size,mul_one]
  have symm : ⟪Q ground,x⟫_ℂ = ⟪ground,Q x⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (MomentumProjection.self_adjoint (data evolution) (level L s))) _ _
  rw [weight,← symm,ray ground,inner_smul_left,norm_mul,RCLike.norm_conj,mul_pow,
    ← weight,vacuum_law,Measure.real,Measure.dirac_apply' _ (level L s)]
  by_cases hs : s = 0
  · simp [hs]
  · simp [hs,Ne.symm hs]

theorem excited_reading {L : Parameter} (hL : L ≠ 0) (s : ℝ)
    {x : space.F} (hx : ⟪ground,x⟫_ℂ = 0) : law evolution x {p | L p = s} = 0 := by
  have h := exact_reading hL s x
  simp [hx] at h
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h

end
end Theory.MaxwellReadings.Radiation
