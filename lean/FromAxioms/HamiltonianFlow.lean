import FromAxioms.LindbladFlow

/-!
# Hamiltonian quantum dynamics

For a single left-right drift, the short steps are conjugations.
Use the same product limit for the superoperator and the matrix.
-/
namespace FromAxioms.Lindblad
noncomputable section
open Matrix QuantumChannels QuantumCode Choi Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius ComplexOrder
universe u
variable {n : Type u} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem jump_apply (K X : Mat n) : jump K X = K * X * Kᴴ := by
  change evolve (fun _ : Unit => K) X = _
  simp [evolve]

theorem power (A X : Mat n) (k : ℕ) : (jump A ^ k) X = A^k * X * (A^k)ᴴ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,jump_apply,ih,conjTranspose_mul]
    simp only [Matrix.mul_assoc]

theorem drift_step {K : Mat n} {L : Op n} (h : ∀ X, L X = K*X + X*Kᴴ) (s : ℝ) :
    step L K s = jump (1 + s • K) := by
  apply ContinuousLinearMap.ext
  intro X
  change X + s • L X + s^2 • jump K X = _
  rw [h,jump_apply,jump_apply]
  simp only [conjTranspose_add,conjTranspose_one,conjTranspose_smul,star_trivial,
    add_mul,mul_add,mul_one,one_mul,Matrix.smul_mul,Matrix.mul_smul]
  module

theorem drift_exp {K : Mat n} {L : Op n} (h : ∀ X, L X = K*X + X*Kᴴ) (t : ℝ) (X : Mat n) :
    exp (t • L) X = exp (t • K) * X * (exp (t • K))ᴴ := by
  have hs := Dynamics.product (show step L K 0 = 1 by simp [step]) (step_rate L K) t
  have hd : HasDerivAt (fun s : ℝ => (1 : Mat n) + s • K) K 0 :=
    (((hasDerivAt_id' (0:ℝ)).smul_const K).const_add 1).congr_deriv (by simp)
  have ht := Dynamics.product (f := fun s : ℝ => (1 : Mat n) + s • K) (by simp) hd t
  let a : Op n →ₗ[ℂ] Mat n :=
    { toFun := fun f => f X
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hc : Continuous (fun U : Mat n => U * X * Uᴴ) :=
    (continuous_id.matrix_mul continuous_const).matrix_mul continuous_id.matrix_conjTranspose
  apply tendsto_nhds_unique (a.continuous_of_finiteDimensional.continuousAt.tendsto.comp hs)
  apply (hc.continuousAt.tendsto.comp ht).congr'
  filter_upwards with k
  dsimp only [Function.comp_apply]
  rw [drift_step h]
  exact (power _ _ _).symm


def unitaryFlow (H : Mat n) (t : ℝ) := exp (t • (-Complex.I • H))

theorem unitary {H : Mat n} (h : H.IsHermitian) (t : ℝ) :
    unitaryFlow H t ∈ unitaryGroup n ℂ := by
  let A := t • (-Complex.I • H)
  have ha : Aᴴ = -A := by simp [A,h.eq]
  rw [mem_unitaryGroup_iff]
  change exp A * (exp A)ᴴ = 1
  rw [← Matrix.exp_conjTranspose,ha,← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right,
    add_neg_cancel,exp_zero]

theorem hamiltonian {H : Mat n} {L : Op n} (hh : H.IsHermitian)
    (he : ∀ X, L X = -Complex.I • (H*X - X*H)) :
    GKSL L ∧ ∀ t : ℝ, unitaryFlow H t ∈ unitaryGroup n ℂ ∧
      ∀ X, exp (t • L) X = unitaryFlow H t * X * (unitaryFlow H t)ᴴ := by
  constructor
  · refine ⟨0,H,fun _ => 0,hh,fun X => ?_⟩
    simp [he,rhs,evolve,loss]
  intro t
  refine ⟨unitary hh t,fun X => drift_exp (K := -Complex.I • H) ?_ t X⟩
  intro X
  rw [he,Matrix.smul_mul,conjTranspose_smul,hh.eq,Matrix.mul_smul]
  simp [smul_sub]


end
end FromAxioms.Lindblad
