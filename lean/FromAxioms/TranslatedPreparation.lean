import FromAxioms.PastPreparation

/-!
# Translating preparations on the complementary side

The vacuum is fixed and the complementary algebra is stable under
backward translation. Conjugating a preparation and averaging therefore
prepares the corresponding averaged vector without increasing the
operator norm.
-/

namespace FromAxioms.CutEntropy.Motion
open Filter Topology MeasureTheory Set
open scoped ComplexInnerProductSpace
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Motion H) (cont : ∀ x, Continuous (fun s => A.Z s x))

def move (B : H →L[ℂ] H) (s : ℝ) : H →L[ℂ] H :=
  (A.Z s).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (B.comp (A.Z (-s)).toContinuousLinearEquiv.toContinuousLinearMap)

omit [CompleteSpace H] in
theorem move_apply (B : H →L[ℂ] H) (s : ℝ) (x : H) :
    A.move B s x = A.Z s (B (A.Z (-s) x)) := rfl

omit [CompleteSpace H] in
theorem move_bound (B : H →L[ℂ] H) (s : ℝ) (x : H) : ‖A.move B s x‖ ≤ ‖B‖ * ‖x‖ := by
  rw [move_apply,LinearIsometryEquiv.norm_map]
  simpa only [LinearIsometryEquiv.norm_map] using B.le_opNorm (A.Z (-s) x)

include cont in
omit [CompleteSpace H] in
theorem move_continuous (B : H →L[ℂ] H) (x : H) : Continuous (fun s => A.move B s x) := by
  let f := fun s => B (A.Z (-s) x)
  have c : Continuous f := B.continuous.comp ((cont x).comp continuous_neg)
  apply continuous_iff_continuousAt.mpr
  intro t
  have h₁ := tendsto_iff_dist_tendsto_zero.mp (c.tendsto t)
  have h₂ := tendsto_iff_dist_tendsto_zero.mp ((cont (f t)).tendsto t)
  have h := h₁.add h₂
  rw [add_zero] at h
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun s => ?_) h
  have d := dist_triangle (A.Z s (f s)) (A.Z s (f t)) (A.Z t (f t))
  rw [(A.Z s).isometry.dist_eq] at d
  exact d

def Backward (M : VonNeumannAlgebra H) : Prop :=
  ∀ B ∈ M, ∀ s : ℝ, s ≤ 0 → A.move B s ∈ M

include cont in
theorem past_prepared {M : VonNeumannAlgebra H} (loc : A.Backward M)
    {a : H} (fix : ∀ t, A.Z t a = a) (T : M.toStarSubalgebra) {ε : ℝ} (he : 0 < ε) :
    ∃ B : M.toStarSubalgebra, ‖B.val‖ ≤ ‖T.val‖ ∧ A.past (T.val a) ε = B.val a := by
  obtain ⟨B,hb,h⟩ := RelativeGraph.past_operator M (A.move T.val)
    (A.move_continuous cont T.val) (loc T.val T.property) (norm_nonneg _)
    (A.move_bound T.val) he
  refine ⟨B,hb,?_⟩
  simp only [h,past,move_apply,fix]

end
end FromAxioms.CutEntropy.Motion
