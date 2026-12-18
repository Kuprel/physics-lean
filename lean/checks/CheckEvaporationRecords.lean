import math.EvaporationVerdict

/-!
# A vanishing energy budget can hide a full bit

The two nonempty alternatives are inaccessible records, outside the
specified radiation space. Each costs 1/(n+2). They are not designated
remnants. The input has energy 1 and the outgoing qubit energy 1−1/(n+2).
This is an obstruction to a proposed inference from energy balance,
not a model of gravitational collapse.
-/

namespace SoftRecord
open Filter Theory.EvaporationRecords Theory.EvaporationEndpoint
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

abbrev Q := EuclideanSpace ℂ (Fin 2)
def ket (i : Fin 2) : Q := EuclideanSpace.single i 1
def basis : HilbertBasis (Fin 2) ℂ Q := (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis
def project (i : Fin 2) : Q →ₗ[ℂ] Q := (EuclideanSpace.projₗ i).smulRight (ket i)

theorem project_apply (i : Fin 2) (v : Q) : project i v = v i • ket i := rfl

theorem joint_isometry (ψ χ : Q) :
    ∑ i, ⟪project i χ, project i ψ⟫_ℂ = ⟪χ, ψ⟫_ℂ := by
  simp [project_apply, ket, PiLp.inner_apply]

def cost (n : ℕ) : ℝ := ((n : ℝ) + 2)⁻¹

def record (n : ℕ) : Emission Q Q (Fin 2) where
  empty := 0
  branch := project
  cost := fun _ => cost n
  nonneg := fun _ => by unfold cost; positivity
  remnants := ∅
  balance := by
    intro ψ
    simp [project_apply, norm_smul, ket, EuclideanSpace.norm_sq_eq, PiLp.norm_single]

theorem record_probability (n : ℕ) (ψ : Q) : (record n).probability ψ = ‖ψ‖ ^ 2 := by
  simpa [Emission.probability, record] using (record n).balance ψ

theorem record_energy (n : ℕ) (ψ : Q) :
    (record n).residual ψ = cost n * ‖ψ‖ ^ 2 := by
  rw [← record_probability n ψ, Emission.probability, Finset.mul_sum]
  rfl

theorem energy_balance (n : ℕ) (ψ : Q) :
    (1 - cost n) * ‖ψ‖ ^ 2 + (record n).residual ψ = ‖ψ‖ ^ 2 := by
  rw [record_energy]
  ring

theorem zero_hidden_energy (ψ : Q) :
    Tendsto (fun n => (record n).residual ψ) atTop (𝓝 0) := by
  have h : Tendsto cost atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  simp_rw [record_energy]
  simpa using h.mul_const (‖ψ‖ ^ 2)

theorem no_soft_control : ¬ SoftControl atTop record := by
  intro hs
  have h := (soft_iff zero_hidden_energy).mp hs (ket 0)
  simp only [record_probability] at h
  have hz : ‖ket 0‖ ^ 2 = 0 := tendsto_nhds_unique tendsto_const_nhds h
  simp [ket, PiLp.norm_single] at hz

/-- Measuring the input label and discarding the result gives this same
map for every regulator. -/
def output (ψ χ x y : Q) : ℂ :=
  ∑ i, ⟪x, project i ψ⟫_ℂ * ⟪project i χ, y⟫_ℂ

theorem output_constant (n : ℕ) : (record n).radiation = output := by
  funext ψ χ x y
  simp [Emission.radiation, Emission.clean, record, output]

theorem record_limit : MatrixLimit atTop (fun n => (record n).radiation) output := by
  intro ψ χ x y
  simp_rw [output_constant]
  exact tendsto_const_nhds

theorem full_trace : CompleteTrace basis output := by
  intro ψ χ
  convert! hasSum_fintype (fun i => output ψ χ (basis i) (basis i)) using 1
  rw [← joint_isometry ψ χ]
  simp only [output, project_apply, inner_smul_left, inner_smul_right]
  simp [basis, EuclideanSpace.basisFun_apply, Fin.sum_univ_two,
    ket, EuclideanSpace.inner_single_right,
    PiLp.single_apply, mul_comm]

theorem probability_stays : TraceWindows basis atTop (fun n => (record n).radiation) :=
  (trace_windows basis record_limit).mp full_trace

theorem no_recorded_remnant (n : ℕ) (ψ : Q) : (record n).remnant ψ = 0 := by
  simp [Emission.remnant, record]

theorem off_diagonal (x y : Q) : output (ket 0) (ket 1) x y = 0 := by
  simp [output, Fin.sum_univ_two, project_apply, ket, PiLp.single_apply]

theorem loses_phase (U W : ℝ → Q ≃ₗᵢ[ℂ] Q) :
    ¬ Scatters U W (fun _ => 0) output := by
  rintro ⟨_, V, _, h⟩
  have he := h (ket 0) (ket 1) (V (ket 0)) (V (ket 1))
  rw [off_diagonal, V.inner_map_map, V.inner_map_map] at he
  simp [ket] at he

/-- Hold the energy spectrum fixed but send the *same* inaccessible
label for both inputs. The radiation then carries the whole state. -/
def fixed (n : ℕ) : Emission Q Q (Fin 2) where
  empty := 0
  branch := fun i => if i = 0 then LinearMap.id else 0
  cost := fun _ => cost n
  nonneg := fun _ => by unfold cost; positivity
  remnants := ∅
  balance := by intro ψ; simp [Fin.sum_univ_two]

theorem same_statistics (n : ℕ) (ψ : Q) :
    (fixed n).probability ψ = (record n).probability ψ ∧
    (fixed n).residual ψ = (record n).residual ψ ∧
    (fixed n).remnant ψ = (record n).remnant ψ ∧
    ∀ δ, (fixed n).soft ψ δ = (record n).soft ψ δ := by
  have hp : (fixed n).probability ψ = (record n).probability ψ := by
    rw [record_probability]
    simp [Emission.probability, fixed, Fin.sum_univ_two]
  refine ⟨hp, ?_, by simp [Emission.remnant, fixed, record], ?_⟩
  · rw [record_energy]
    simp [Emission.residual, fixed, Fin.sum_univ_two]
  · intro δ
    by_cases h : cost n < δ
    · simpa [Emission.soft, Emission.probability, fixed, record, h] using hp
    · simp [Emission.soft, fixed, record, h]

def identityOutput (ψ χ x y : Q) := ⟪x, ψ⟫_ℂ * ⟪χ, y⟫_ℂ

theorem fixed_output (n : ℕ) : (fixed n).radiation = identityOutput := by
  funext ψ χ x y
  simp [Emission.radiation, Emission.clean, fixed, Fin.sum_univ_two, identityOutput]

theorem fixed_limit : MatrixLimit atTop (fun n => (fixed n).radiation) identityOutput := by
  intro ψ χ x y
  simp_rw [fixed_output]
  exact tendsto_const_nhds

theorem agree_on_basis (i : Fin 2) (x y : Q) :
    output (ket i) (ket i) x y = identityOutput (ket i) (ket i) x y := by
  fin_cases i <;>
    simp [output, identityOutput, Fin.sum_univ_two, project_apply, ket, PiLp.single_apply]

theorem fixed_preserves_phase (U : ℝ → Q ≃ₗᵢ[ℂ] Q) :
    Scatters U U (fun _ => 0) identityOutput :=
  ⟨fun _ _ => rfl, LinearIsometry.id, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem fixed_common : CommonRay atTop fixed :=
  common_of_isometry LinearIsometry.id fixed_limit (fun _ _ _ _ => rfl)

/-- At every cutoff, every proposed hidden state misses at least half
the probability for one of the two basis inputs. -/
theorem record_margin (n : ℕ) (u : Hidden (Fin 2)) (hu : ‖u‖ = 1) :
    ∃ i, (1 : ℝ) / 2 ≤ ‖ket i‖ ^ 2 - ‖(record n).projected u (ket i)‖ ^ 2 := by
  have e (i : Fin 2) :
      ‖(record n).projected u (ket i)‖ ^ 2 = ‖u (some i)‖ ^ 2 := by
    fin_cases i <;> simp [Emission.projected, Fintype.sum_option, Emission.op, record,
      project_apply, ket, Fin.sum_univ_two, norm_smul, PiLp.norm_single]
  have hsum := EuclideanSpace.norm_sq_eq u
  rw [hu, Fintype.sum_option, Fin.sum_univ_two] at hsum
  by_contra! h
  have h0 := h 0
  have h1 := h 1
  rw [e] at h0 h1
  simp [ket, PiLp.norm_single] at h0 h1
  linarith [sq_nonneg ‖u none‖]

theorem record_not_common : ¬ CommonRay atTop record := by
  rintro ⟨u, hu, hp⟩
  have h (i : Fin 2) := (hp (ket i)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨n, h0, h1⟩ := ((h 0).and (h 1)).exists
  obtain ⟨i, hi⟩ := record_margin n (u n) (hu n)
  fin_cases i
  · exact (not_lt.mpr hi) h0
  · exact (not_lt.mpr hi) h1

/-- For either basis input the radiation alone has purity one. -/
theorem basis_purity (i : Fin 2) :
    blockSquare basis output (ket i) (ket i) Finset.univ = 1 ∧
    blockSquare basis identityOutput (ket i) (ket i) Finset.univ = 1 := by
  simp_rw [blockSquare, agree_on_basis]
  fin_cases i <;> simp [basis, identityOutput, Fin.sum_univ_two, ket,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, PiLp.single_apply]

/-- A normalized Bell input divides each block by two and its squared
norm by four. The purity includes the external reference. -/
theorem bell_purity :
    qubitPurity basis output (ket 1) (ket 0) Finset.univ / 4 = 1 / 2 ∧
    qubitPurity basis identityOutput (ket 1) (ket 0) Finset.univ / 4 = 1 := by
  have he (i j : Fin 2) :
      blockSquare basis identityOutput (ket i) (ket j) Finset.univ = 1 := by
    fin_cases i <;> fin_cases j <;> simp [blockSquare, basis, identityOutput, Fin.sum_univ_two,
      ket, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, PiLp.single_apply]
  have hz : blockSquare basis output (ket 1) (ket 0) Finset.univ = 0 := by
    simp [blockSquare, output, Fin.sum_univ_two, project_apply, ket, PiLp.single_apply]
  have hz' : blockSquare basis output (ket 0) (ket 1) Finset.univ = 0 := by
    simp [blockSquare, off_diagonal]
  norm_num [qubitPurity, (basis_purity _).1, he, hz, hz']

open Theory.EvaporationOrder Theory.EvaporationTests
  Theory.EvaporationVerdict

theorem tracked : Tracked basis atTop record := by
  refine ⟨fun ψ χ x y => (record_limit ψ χ x y).cauchy_map, fun ψ _ => ?_, probability_stays⟩
  simp_rw [no_recorded_remnant]
  exact tendsto_const_nhds.cauchy_map

/-- A fixed two-by-two minor misses by exactly one at every resolution. -/
theorem witness (U W : ℝ → Q ≃ₗᵢ[ℂ] Q) : Obstruction atTop record U W := by
  refine Or.inr (Or.inl ⟨ket 0, ket 0, ket 0, ket 0, ket 1, ket 1, 1, one_pos, ?_⟩)
  filter_upwards with n
  rw [output_constant, off_diagonal, zero_mul, agree_on_basis, agree_on_basis]
  simp [identityOutput, ket]

/-- Both regulated series have well defined output states for all
finite references. Only the second series returns the input. -/
theorem opposite (U : ℝ → Q ≃ₗᵢ[ℂ] Q) :
    ¬ Returns atTop record U U ∧ Returns atTop fixed U U := by
  have hr : Recovers atTop fixed U U := by
    refine (recovers_iff_endpoint U U fixed_limit (r := fun _ => 0) ?_).mpr
      (fixed_preserves_phase U)
    intro ψ _
    simp only [Emission.remnant, fixed, Finset.sum_empty]
    exact tendsto_const_nhds
  exact ⟨(obstruction U U tracked).mpr (witness U U),
    (returns_iff U U (track_of_recovery basis hr)).mpr hr⟩

end
end SoftRecord

#print axioms SoftRecord.joint_isometry
#print axioms SoftRecord.energy_balance
#print axioms SoftRecord.zero_hidden_energy
#print axioms SoftRecord.no_soft_control
#print axioms SoftRecord.probability_stays
#print axioms SoftRecord.no_recorded_remnant
#print axioms SoftRecord.loses_phase
#print axioms SoftRecord.same_statistics
#print axioms SoftRecord.fixed_output
#print axioms SoftRecord.fixed_limit
#print axioms SoftRecord.agree_on_basis
#print axioms SoftRecord.fixed_preserves_phase
#print axioms SoftRecord.fixed_common
#print axioms SoftRecord.record_margin
#print axioms SoftRecord.record_not_common
#print axioms SoftRecord.basis_purity
#print axioms SoftRecord.bell_purity
#print axioms SoftRecord.tracked
#print axioms SoftRecord.witness
#print axioms SoftRecord.opposite
