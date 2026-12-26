import math.PacketAmplitudes

/-!
# Strict vacuum loss as the cutoff increases

The first-order state gains orthogonal components. Each new
component contributes strictly positively for the broad tests.
This includes comparison with the infinite tower.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open BosonLevels SpatialSource ScatteringResponse MeasureTheory
open scoped InnerProductSpace ContDiff

theorem norm_gain {x y : Fock} (h : ∀ i, x i = 0 ∨ x i = y i)
    (e : ∃ i, x i = 0 ∧ y i ≠ 0) : ‖x‖^2 < ‖y‖^2 := by
  obtain ⟨j,a,b⟩ := e
  have ne : y - x ≠ 0 := sub_ne_zero.mpr fun q => b (q ▸ a)
  have d : ⟪x,y-x⟫_ℂ = 0 := by
    rw [lp.inner_eq_tsum]
    refine HasSum.tsum_eq (hasSum_zero.congr_fun fun i => ?_)
    change ⟪x i,y i-x i⟫_ℂ = 0
    rcases h i with g|g
    · rw [g,inner_zero_left]
    rw [g,sub_self,inner_zero_right]
  have f := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x (y-x) d
  rw [add_sub_cancel] at f
  linarith [sq_pos_of_pos (norm_pos_iff.mpr ne)]

def excited (m : Depth) (J : Pulse) (R : ℝ) := linearTerm time (smear J (device m)) ground R

variable {g : Location → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    {R : ℝ} (hr : 0 < R) (hc : SpatialSource.Covers (realTest hg hk) R)

include hr hc in
theorem amplitude (m : Depth) (j : ℕ) :
    excited m (realTest hg hk) R (oneIndex j) =
      if (j:Depth) < m then -Complex.I * ∫ p, g p • channel j p else 0 := by
  rw [excited,← read_basis,linear_read time (device_cont m) time_ground _ hg hk hr hc]
  split_ifs with h
  · simp_rw [line_at,ite_eq_left h]
  simp [line_at,h]

include hr hc in
theorem absent (m : Depth) {x : Occupation} (e : x ∉ Set.range oneIndex) :
    excited m (realTest hg hk) R x = 0 := by
  rw [excited,← read_basis,linear_read time (device_cont m) time_ground _ hg hk hr hc]
  simp [device_line,device_miss _ _ x e]

include hr hc in
theorem strict_excitation (h : Broad g) :
    StrictMono (fun m : Depth => ‖excited m (realTest hg hk) R‖^2) := by
  intro m n mn
  apply norm_gain
  · intro i
    by_cases e : i ∈ Set.range oneIndex
    · obtain ⟨j,rfl⟩ := e
      rw [amplitude hg hk hr hc,amplitude hg hk hr hc]
      by_cases t : (j:Depth) < m
      · rw [ite_eq_left t,ite_eq_left (t.trans mn)]
        exact Or.inr rfl
      exact Or.inl (ite_eq_right t)
    exact Or.inl (absent hg hk hr hc m e)
  obtain ⟨j,a⟩ := WithTop.ne_top_iff_exists.mp mn.ne_top
  have jm : (j:Depth) = m := a
  refine ⟨oneIndex j,?_⟩
  rw [amplitude hg hk hr hc,amplitude hg hk hr hc,ite_eq_right (not_lt.mpr jm.ge),
    ite_eq_left (jm.trans_lt mn)]
  exact ⟨rfl,mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (h j)⟩

def vacuumCoeff (m : Depth) (J : Pulse) (R : ℝ) := ScatteringResponse.coefficient time (smear J (device m)) ground R 2

include hr hc in
theorem strict_loss (h : Broad g) :
    StrictAnti (fun m : Depth => (vacuumCoeff m (realTest hg hk) R).re) := by
  intro m n mn
  have a (p : Depth) : 2 * (vacuumCoeff p (realTest hg hk) R).re =
      -‖excited p (realTest hg hk) R‖^2 :=
    loss time (smear_regular _ (device_cont p))
      (real_symmetric (device_cont p) (device_symm p) hg hk) ground R
  have u := strict_excitation hg hk hr hc h mn
  dsimp only at u ⊢
  linarith [a m,a n]

end
end Theory.KaluzaKlein
