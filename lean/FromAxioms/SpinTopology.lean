import FromAxioms.SpinLift

/-!
# The Lorentz projection is a covering map

The spinor group is closed in the complex matrices. The target is locally
compact because the future condition on a Lorentz matrix is equivalent to
the closed inequality Λ₀₀ ≥ 1. The open mapping theorem for groups then
turns the two-element kernel into a topological double cover.
-/

namespace FromAxioms.SpinTopology
open SpinFrame Wigner Matrix Topology
noncomputable section

theorem continuous_mat : Continuous mat :=
  (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous

theorem continuous_matrix : Continuous matrix := by
  apply _root_.continuous_matrix
  intro i j
  simp only [matrix,LinearMap.toMatrix'_apply]
  have c : Continuous (fun A : Spinor => mat A * pack (Pi.single j 1) * (mat A)ᴴ) :=
    (continuous_mat.mul continuous_const).mul continuous_mat.matrix_conjTranspose
  exact (continuous_apply i).comp (unpack.continuous_of_finiteDimensional.comp c)

theorem continuous_project : Continuous project := by
  apply continuous_induced_rng.mpr
  apply continuous_induced_rng.mpr
  apply Units.continuous_iff.mpr
  refine ⟨continuous_matrix,?_⟩
  change Continuous fun A => toMatrix ((project A : timeKeeping)⁻¹)
  have e : (fun A => toMatrix ((project A : timeKeeping)⁻¹)) = fun A => matrix A⁻¹ := by
    funext A
    rw [← project_matrix,map_inv]
    rfl
  rw [e]
  exact continuous_matrix.comp continuous_inv

theorem sigma_compact_source : SigmaCompactSpace Spinor := by
  let : SigmaCompactSpace Mat := (inferInstance : SigmaCompactSpace (Fin 2 → Fin 2 → ℂ))
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).sigmaCompactSpace

theorem closed_future : IsClosed (timeKeeping : Set (Matrix.GeneralLinearGroup (Fin 4) ℝ)) := by
  have c : Continuous (fun M : Frameˣ => M.val) := Units.continuous_val
  have eq : (timeKeeping : Set Frameˣ) =
      {M | M.valᵀ * Gauge.metric * M.val = Gauge.metric} ∩ {M | 1 ≤ M.val 0 0} := by
    ext M
    change IsFrame M.val ∧ 0 < M.val 0 0 ↔ IsFrame M.val ∧ 1 ≤ M.val 0 0
    exact ⟨fun ⟨h,h'⟩ => ⟨h,h.one_le_time h'⟩,fun ⟨h,h'⟩ => ⟨h,zero_lt_one.trans_le h'⟩⟩
  rw [eq]
  exact (isClosed_eq ((c.matrix_transpose.mul continuous_const).mul c) continuous_const).inter
    (isClosed_le continuous_const (c.matrix_elem 0 0))

theorem locally_compact_target : LocallyCompactSpace (↥Helicity.properFrames) := by
  let : LocallyCompactSpace Frame := (inferInstance : LocallyCompactSpace (Fin 4 → Fin 4 → ℝ))
  let : LocallyCompactSpace Frameˣ :=
    (Units.isClosedEmbedding_embedProduct (α := Frame)).locallyCompactSpace
  let : LocallyCompactSpace (↥timeKeeping) := closed_future.locallyCompactSpace
  have c : Continuous toMatrix := Units.continuous_val.comp continuous_subtype_val
  have h : IsClosed (Helicity.properFrames : Set timeKeeping) :=
    isClosed_eq c.matrix_det continuous_const
  exact h.locallyCompactSpace

theorem open_map : IsOpenMap project := by
  let := sigma_compact_source
  let := locally_compact_target
  exact project.isOpenMap_of_sigmaCompact SpinLift.onto continuous_project

theorem covering : IsCoveringMap project := by
  have f : (project.ker : Set Spinor).Finite := by
    refine (Set.finite_singleton (1:Spinor) |>.insert (-1)).subset ?_
    exact fun _ h => (SpinFrame.kernel h).symm
  have q := open_map.isQuotientMap continuous_project SpinLift.onto
  exact (q.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom f.isDiscrete).isCoveringMap

end
end FromAxioms.SpinTopology
