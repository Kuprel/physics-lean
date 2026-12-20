import math.CappedPacket

/-!
# Matrix realization and the large-rank two-point limit

Use the action normalization of each extremal mode. On the matrix
side the vectors are normalized projected traces. The uncut kernel
is recovered at two interior points after multiplying by n².
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open MatrixOscillator MatrixOscillator.TraceBasis Filter Topology BosonLevels
open scoped InnerProductSpace ComplexConjugate

def tracePacket (n : ℕ) [NeZero n] (z : ℂ) : MatrixSpace n :=
  ∑ j : Mode n, component n z j.val • oneTrace n (some j)

theorem packet_image (n : ℕ) [NeZero n] (z : ℂ) :
    toMatrix n (finitePacket n z) = tracePacket n z := by
  simp only [finitePacket,retained,tracePacket,map_sum,map_smul,compare_single]

theorem projected_image (n : ℕ) [NeZero n] {p : Point} (hp : Inside p) :
    toMatrix n ((Capped n).orthogonalProjectionOnto (packet n hp)) = tracePacket n (disk p) := by
  rw [projection,packet_image]

theorem finite_kernel (n : ℕ) (z w : ℂ) :
    ⟪finitePacket n z,finitePacket n w⟫_ℂ =
      ∑ j ∈ Finset.range (n-1), conj (component n z j) * component n w j := by
  change ⟪(finitePacket n z).val,(finitePacket n w).val⟫_ℂ = _
  conv_lhs => lhs; rw [finitePacket,Submodule.coe_sum]
  rw [sum_inner,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [Submodule.coe_smul,retained_value,inner_smul_left,read_basis,retained_at]

theorem trace_kernel (n : ℕ) [NeZero n] (z w : ℂ) :
    ⟪tracePacket n z,tracePacket n w⟫_ℂ =
      ∑ j ∈ Finset.range (n-1), conj (component n z j) * component n w j := by
  rw [← packet_image,← packet_image,LinearIsometryEquiv.inner_map_map,finite_kernel]

theorem rescale (n : ℕ) [NeZero n] (z : ℂ) (j : ℕ) :
    (n:ℂ) * component n z j = component 1 z j := by
  have d : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have a : (n:ℝ) * scale n (j+2) = scale 1 (j+2) := by
    unfold scale
    push_cast
    field_simp
  rw [component,component,← mul_assoc,← Complex.ofReal_natCast,
    ← Complex.ofReal_mul,a]

theorem trace_limit {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    Tendsto (fun n : ℕ => (↑(n+2:ℕ):ℂ)^2 *
      ⟪tracePacket (n+2) z,tracePacket (n+2) w⟫_ℂ)
      atTop (𝓝 (radialKernel 1 (conj z*w))) := by
  apply Tendsto.congr _ ((two_points 1 hz hw).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  intro n
  rw [trace_kernel,show n+2-1 = n+1 by omega,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← rescale (n+2) z j,← rescale (n+2) w j,map_mul,map_natCast]
  ring

end
end Theory.KaluzaKlein
