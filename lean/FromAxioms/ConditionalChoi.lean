import FromAxioms.ChoiRank
import FromAxioms.SemigroupGenerator

/-!
# Conditional positivity at the identity

A completely positive path starting at the identity gives a Hermitian
Choi derivative, positive on the kernel of the initial Choi matrix.
The generator also annihilates the trace when the path preserves it.
-/
namespace FromAxioms.Lindblad
noncomputable section
open Matrix QuantumChannels QuantumCode Choi Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius ComplexOrder
universe u
variable {n : Type u} [Fintype n] [DecidableEq n]

abbrev Mat (n : Type*) := Matrix n n ℂ
abbrev Endo (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] := V →L[ℂ] V
abbrev Op (n : Type*) [Fintype n] := Endo (Mat n)

def J (f : Op n) : Mat (n × n) := Choi.matrix f.toLinearMap

theorem J_continuous : Continuous (J (n := n)) := by
  let l : Op n →ₗ[ℂ] Mat (n × n) :=
    { toFun := J
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact l.continuous_of_finiteDimensional

omit [DecidableEq n] [Fintype n] in
theorem closed_hermitian : IsClosed {X : Mat n | X.IsHermitian} :=
  isClosed_eq continuous_id.matrix_conjTranspose continuous_id

omit [DecidableEq n] in
theorem closed_psd : IsClosed {X : Mat n | X.PosSemidef} := by
  simp_rw [posSemidef_iff_dotProduct_mulVec,Set.ofPred_and,Set.ofPred_forall]
  refine closed_hermitian.inter (isClosed_iInter fun x => isClosed_le continuous_const ?_)
  simp only [dotProduct,Matrix.mulVec]
  fun_prop

theorem cp_iff (f : Op n) : CP f.toLinearMap ↔ (J f).PosSemidef := choi

theorem cp_closed : IsClosed {f : Op n | CP f.toLinearMap} := by
  simp_rw [cp_iff]
  exact closed_psd.preimage J_continuous

def ExponentialChannels (L : Op n) :=
  ∀ t : ℝ, 0 ≤ t → IsChannel (exp (t • L)).toLinearMap

def quot (L : Op n) (t : ℝ) := t⁻¹ • (exp (t • L) - 1)

theorem quot_limit (L : Op n) : Tendsto (quot L) (𝓝[>] 0) (𝓝 L) := by
  simpa [quot] using! (hasDerivAt_exp_smul_const L (0:ℝ)).tendsto_slope_zero_right

theorem J_quot (L : Op n) (t : ℝ) :
    J (quot L t) = t⁻¹ • (J (exp (t • L)) - J (1 : Op n)) := by rfl


omit [DecidableEq n] in
theorem cp_one : CP (1 : Op n).toLinearMap :=
  fun _ _ _ h => h

variable {L : Op n}

theorem ExponentialChannels.hermitian (h : ExponentialChannels L) :
    (J L).IsHermitian := by
  refine closed_hermitian.mem_of_tendsto (J_continuous.continuousAt.tendsto.comp (quot_limit L)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change (J (quot L t)).IsHermitian
  rw [J_quot]
  have hu := ((cp_iff _).mp (h t (le_of_lt ht)).cp).isHermitian
  exact (hu.sub ((cp_iff _).mp cp_one).isHermitian).smul (by simp [IsSelfAdjoint])

theorem ExponentialChannels.conditional (h : ExponentialChannels L)
    (P : Mat (n × n)) (hp : P * J (1 : Op n) = 0) :
    (P * J L * Pᴴ).PosSemidef := by
  have hc : Continuous (fun f : Op n => P * J f * Pᴴ) :=
    (continuous_const.matrix_mul J_continuous).matrix_mul continuous_const
  refine closed_psd.mem_of_tendsto (hc.continuousAt.tendsto.comp (quot_limit L)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change (P * J (quot L t) * Pᴴ).PosSemidef
  rw [J_quot,Matrix.mul_smul,Matrix.smul_mul,mul_sub,hp,sub_zero]
  exact (((cp_iff _).mp (h t (le_of_lt ht)).cp).mul_mul_conjTranspose_same P).smul
    (inv_nonneg.mpr (le_of_lt ht))

theorem ExponentialChannels.traceless (h : ExponentialChannels L) (X : Mat n) :
    (L X).trace = 0 := by
  let a : Op n →ₗ[ℂ] ℂ :=
    { toFun := fun f => (f X).trace
      map_add' := fun _ _ => trace_add _ _
      map_smul' := fun r f => trace_smul r (f X) }
  apply tendsto_nhds_unique (a.continuous_of_finiteDimensional.continuousAt.tendsto.comp
    (quot_limit L))
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 = (t⁻¹ • (exp (t • L) X - X)).trace
  rw [trace_smul,trace_sub,show (exp (t • L) X).trace = _ from (h t (le_of_lt ht)).tp X,
    sub_self,smul_zero]


end
end FromAxioms.Lindblad
