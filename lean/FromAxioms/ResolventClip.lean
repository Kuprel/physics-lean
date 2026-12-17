import FromAxioms.RelativeGraphCores

/-!
# Clipping a relative graph trial in operator norm

For a trial B, multiply on the right by a continuous contraction D of
B*B which is one below L² and L²/s above it. The two norm decreases
jointly control the cross term against any commuting Y of norm at most L.
This supplies a uniform bound independent of the input vectors.
-/
namespace FromAxioms.RelativeGraph.Resolvent
noncomputable section
open DoubleCommutant Submodule Set
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {a b c x y u v : H} {B X Y : H →L[ℂ] H}

theorem real_cfc_mem (hB : B ∈ M) (h : IsSelfAdjoint B)
    (g : C(spectrum ℝ B,ℝ)) : cfcHom h g ∈ M := by
  rw [← VonNeumannAlgebra.commutant_commutant M]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro T ht
  have e : Commute B T := VonNeumannAlgebra.mem_commutant_iff.mp ht B hB
  exact (Commute.cfcHom h e (by rw [h.star_eq];exact e) g).symm

theorem real_cfc_self (h : IsSelfAdjoint B) (g : C(spectrum ℝ B,ℝ)) :
    IsSelfAdjoint (cfcHom h g) := by
  rw [IsSelfAdjoint,← map_star]
  congr 1

theorem le_form {P Q : H →L[ℂ] H} (h : P ≤ Q) (x : H) :
    (⟪P x,x⟫_ℂ).re ≤ (⟪Q x,x⟫_ℂ).re := by
  have e := ((ContinuousLinearMap.le_def _ _).mp h).re_inner_nonneg_left x
  change 0 ≤ (⟪(Q-P) x,x⟫_ℂ).re at e
  simpa only [sub_apply,inner_sub_left,Complex.sub_re,sub_nonneg] using e

theorem square_form (T : H →L[ℂ] H) (x : H) :
    (⟪(star T * T) x,x⟫_ℂ).re = ‖T x‖^2 := by
  rw [mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) (T x)

theorem scalar_clip {t L : ℝ} (ht : 0 ≤ t) (hL : 0 < L) :
    let d := L^2 / max (L^2) t
    let r := Real.sqrt (1-d)
    d*d + r*r ≤ 1 ∧ d*t*d + L^2*(r*r) ≤ t ∧ d*t*d ≤ L^2 ∧ r*r = 1-d := by
  intro d r
  have l : 0 < L^2 := by positivity
  have den := lt_of_lt_of_le l (le_max_left (L^2) t)
  have d0 : 0 ≤ d := div_nonneg l.le den.le
  have d1 : d ≤ 1 := (div_le_one den).mpr (le_max_left _ _)
  have r2 : r*r = 1-d := by rw [← sq,Real.sq_sqrt (sub_nonneg.mpr d1)]
  rw [r2]
  refine ⟨by nlinarith,?_,?_,rfl⟩
  · rcases le_total t (L^2) with h|h
    · have e : d = 1 := by dsimp [d];rw [max_eq_left h,div_self l.ne']
      rw [e];simp
    have e : d*t = L^2 := by
      dsimp [d]
      rw [max_eq_right h,div_mul_cancel₀ _ (l.trans_le h).ne']
    rw [e]
    linarith
  have b : d*t ≤ L^2 := by
    have k := mul_le_mul_of_nonneg_left (le_max_right (L^2) t) d0
    simpa only [d,div_mul_cancel₀ _ den.ne'] using k
  exact (mul_le_of_le_one_right (mul_nonneg d0 ht) d1).trans b

structure Clip (M : VonNeumannAlgebra H) (B : H →L[ℂ] H) (L : ℝ) where
  D : H →L[ℂ] H
  R : H →L[ℂ] H
  d : D ∈ M
  r : R ∈ M
  sd : IsSelfAdjoint D
  sr : IsSelfAdjoint R
  rest : R * R = 1 - D
  one : D * D + R * R ≤ 1
  two : D * (star B * B) * D + (L^2) • (R * R) ≤ star B * B
  bound : D * (star B * B) * D ≤ (L^2) • (1 : H →L[ℂ] H)

theorem exists_clip (hB : B ∈ M) {L : ℝ} (hL : 0 < L) : Nonempty (Clip M B L) := by
  let A := star B * B
  have m : A ∈ M := mul_mem (star_mem hB) hB
  have h : IsSelfAdjoint A := .star_mul_self _
  let id : C(spectrum ℝ A,ℝ) := (ContinuousMap.id ℝ).restrict (spectrum ℝ A)
  let d : C(spectrum ℝ A,ℝ) := ⟨fun z => L^2 / max (L^2) z.val,
    continuous_const.div (continuous_const.max continuous_subtype_val)
      (fun z => (lt_of_lt_of_le (sq_pos_of_pos hL) (le_max_left _ z.val)).ne')⟩
  let r : C(spectrum ℝ A,ℝ) := ⟨fun z => Real.sqrt (1-d z),
    (continuous_const.sub d.continuous).sqrt⟩
  have f (z : spectrum ℝ A) :
      d z*d z+r z*r z ≤ 1 ∧ d z*id z*d z + L^2*(r z*r z) ≤ id z ∧
      d z*id z*d z ≤ L^2 ∧ r z*r z = 1-d z :=
    scalar_clip (spectrum_nonneg_of_nonneg (star_mul_self_nonneg B) z.property) hL
  have i : cfcHom h id = A := cfcHom_id h
  refine ⟨⟨_,_,real_cfc_mem m h d,real_cfc_mem m h r,real_cfc_self h d,
    real_cfc_self h r,?_,?_,?_,?_⟩⟩
  · have e : r * r = 1 - d := ContinuousMap.ext fun z => (f z).2.2.2
    rw [← map_mul,e,map_sub,map_one]
  · have e : d*d+r*r ≤ 1 := fun z => (f z).1
    simpa only [map_add,map_mul,map_one] using cfcHom_mono h e
  · have e : d*id*d + (L^2) • (r*r) ≤ id := fun z => (f z).2.1
    simpa only [map_add,map_mul,map_smul,i] using cfcHom_mono h e
  have e : d*id*d ≤ (L^2) • (1 : C(spectrum ℝ A,ℝ)) := by
    intro z
    change d z * id z * d z ≤ L^2 * 1
    simpa using (f z).2.2.1
  simpa only [map_mul,map_smul,map_one,i] using cfcHom_mono h e

end
end FromAxioms.RelativeGraph.Resolvent
