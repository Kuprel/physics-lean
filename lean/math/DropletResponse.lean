import math.DropletDuality
import math.SpatialLimit

/-!
# Classical limit of the time-ordered source functional

For every fixed smooth compact spacetime source, even complex and of
arbitrary amplitude, the full outgoing vacuum approaches a scalar
multiple of the vacuum. The scalar is computed directly from the
classical disk field.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MatrixOscillator SpatialSource ScatteringResponse Filter Topology Real FermiEdge
open scoped InnerProductSpace

theorem classical_cont : Continuous classical := by
  rw [funext classical_exact]
  unfold gap delta
  fun_prop (disch := intros; positivity)

def inverseHeight (p : Place) := (exp p.2)⁻¹
theorem inverseHeight_cont : Continuous inverseHeight := by
  unfold inverseHeight
  fun_prop (disch := intros; positivity)

def width (n : ℕ) := √(2 * deficit n)

theorem spread_eq (n : ℕ) (p : Place) : spread n p = inverseHeight p * width n := by
  rw [spread, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (exp_pos _).le,
    inverseHeight, width, div_eq_inv_mul]

theorem width_limit : Tendsto (fun m => width (m+1)) atTop (𝓝 0) := by
  have h := ((edge_limit.comp (tendsto_add_atTop_nat 1)).const_mul 2).sqrt
  rw [mul_zero, Real.sqrt_zero] at h
  exact h

def classicalResponse (J : Current) := SpatialSource.phase J classical

def deviation (n : ℕ) [NeZero n] (J : Current) :=
  ‖out (matrixFlow n) (planeSmear (plane n) J) (empty n) - classicalResponse J • empty n‖

theorem response_estimate (n : ℕ) [NeZero n] {J : Current}
    (k : Bounds J classical inverseHeight) : deviation n J ≤ k.bound (width n) := by
  rw [deviation, plane_transfer, classicalResponse]
  exact k.estimate classical_cont inverseHeight_cont (matrixBulk_cont n) (matrixBulk_norm n)
    (fixed_empty n) (Real.sqrt_nonneg _) (fun p => (bulk_vector n p).trans_eq (spread_eq n p))

theorem state_limit (J : Current) : Tendsto (fun m => deviation (m+1) J) atTop (𝓝 0) := by
  obtain ⟨k⟩ := bounds J classical_cont inverseHeight_cont
  exact squeeze_zero (fun _ => norm_nonneg _) (fun m => response_estimate (m+1) k)
    (k.vanishes width_limit)

theorem particle_state_limit (J : Current) :
    Tendsto (fun m : ℕ => ‖out (particleFlow (m+1)) (smear J (particleBulk (m+1))) (filled (m+1))
      - classicalResponse J • filled (m+1)‖) atTop (𝓝 0) := by
  apply (state_limit J).congr
  intro m
  rw [deviation, ← (MatrixOscillator.unitary (m+1)).norm_map, map_sub, bulk_out, map_smul, vacuum_map]

theorem generating_limit (J : Current) :
    Tendsto (fun m => matrixResponse (m+1) J) atTop (𝓝 (classicalResponse J)) ∧
      Tendsto (fun m => particleResponse (m+1) J) atTop (𝓝 (classicalResponse J)) := by
  have h : Tendsto (fun m => matrixResponse (m+1) J) atTop (𝓝 (classicalResponse J)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun m => DenseEffect.scalar_error (norm_empty (m+1)) _ _) (state_limit J)
  exact ⟨h,h.congr (fun m => bulk_response (m+1) J)⟩

theorem explicit_phase (J : Current) :
    classicalResponse J =
      Complex.exp (-Complex.I * ∫ t, ∫ p : Place, J.val (t,p) * Complex.ofReal
        (1/2 - delta p.1 (exp p.2) / (2 * gap p.1 (exp p.2)))) := by
  simp only [classicalResponse, SpatialSource.phase, smear, smul_eq_mul, classical_exact]

end
end Theory.Droplet
