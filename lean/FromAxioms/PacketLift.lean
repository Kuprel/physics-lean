import FromAxioms.ScalarRealTime

/-!
# The scalar sector inside the local reflection space

The unmodified embedding preserves the vacuum and the centered
sector orthogonally. Its adjoint therefore recovers every scalar
state exactly, even though a clipped product may lie outside this
sector. This allows norm estimates before the compression.
-/
namespace FromAxioms.PacketLift
open BulkState BulkSymmetry PositiveTime SlabSpace SlabContraction
open ScalarTransfer (Model)
open ScalarHamiltonian (K)
open ComplexOrbit (pack vac R J)
open FieldProducts (Packet ket obs)
open SmearFourth (Weak)
open scoped InnerProductSpace
noncomputable section
variable {t : ℝ} {ht : Weak t} (C : Realization ht) (A : Model ht)

theorem mean {x : algebra ht} (a : Future ht x) : state ht x = 0 := by
  induction a with
  | zero => exact map_zero _
  | atom u => simp [atom,center,BulkState.normalized]
  | add _ _ i j => rw [map_add,i,j,add_zero]
  | scale _ _ i => rw [map_smul,i,smul_zero]

theorem perpendicular (x : A.H) : ⟪base C A (skip ht) x,vacuum C (skip ht)⟫_ℝ = 0 := by
  refine A.dense.induction_on x (isClosed_eq (by fun_prop) continuous_const) ?_
  intro w
  rw [base_j]
  unfold onWords onLocal vacuum
  simp only [onLocal,LinearMap.comp_apply,C.gram]
  change state ht (w.val * 1) = 0
  rw [mul_one]
  exact mean w.property

theorem unit : ‖vacuum C (skip ht)‖^2 = 1 := by
  rw [← real_inner_self_eq_norm_sq]
  unfold vacuum onLocal
  simp only [LinearMap.comp_apply,C.gram]
  change state ht (1*1) = 1
  rw [one_mul,BulkState.normalized]

theorem preserve (x : A.H) : ‖base C A (skip ht) x‖^2 = ‖x‖^2 := by
  refine A.dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro w
  rw [base_j,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,A.gram]
  unfold onWords onLocal
  simp only [LinearMap.comp_apply,C.gram]
  rfl

theorem orthogonal_sum (a : ℝ) (x : A.H) :
    ‖a • vacuum C (skip ht) + base C A (skip ht) x‖^2 = a^2 + ‖x‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_comm,perpendicular,preserve,
    norm_smul,mul_pow,unit,Real.norm_eq_abs,sq_abs]
  ring

theorem isometry (x : K A) : ‖lift C A (skip ht) x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [ComplexOrbit.sqnorm,ComplexOrbit.sqnorm]
  change ‖(0:ℂ)‖^2 +
    (‖(vac x).re • vacuum C (skip ht) + base C A (skip ht) (R x).val‖^2 +
      ‖(vac x).im • vacuum C (skip ht) + base C A (skip ht) (J x).val‖^2) = _
  rw [orthogonal_sum,orthogonal_sum,norm_zero,Complex.sq_norm,Complex.normSq_apply]
  simp only [Submodule.norm_coe]
  ring

def project := ContinuousLinearMap.adjoint (lift C A (skip ht))

theorem recover (x : K A) : project C A (lift C A (skip ht) x) = x := by
  have a := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp (isometry C A)
  exact DFunLike.congr_fun a x

theorem project_le (x : ComplexOrbit.Space C.H) : ‖project C A x‖ ≤ ‖x‖ := by
  have a := ContinuousLinearMap.opNorm_le_bound (lift C A (skip ht)) zero_le_one
    (fun y => by rw [isometry,one_mul])
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  unfold project
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) a

def encode (x : domain ht) : ComplexOrbit.Space C.H := pack 0 (C.j x) 0

theorem dist_le (x y : domain ht) :
    ‖encode C x - encode C y‖^2 ≤ state ht ((x.val-y.val)^2) := by
  rw [ComplexOrbit.sqnorm]
  change ‖(0:ℂ)-0‖^2 + (‖C.j x - C.j y‖^2 + ‖(0:C.H)-0‖^2) ≤ _
  rw [sub_zero,sub_zero,norm_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,
    add_zero,← map_sub,← real_inner_self_eq_norm_sq,C.gram]
  exact BulkPackets.reflected_le (x.val-y.val)

theorem project_packet (v : Packet) : project C A (encode C (translated v 0)) = ket A v := by
  have k := SlabSpace.lifted C A (skip ht) v le_rfl
  rw [(ScalarHamiltonian.flow A).zero] at k
  exact (congrArg (project C A) k).symm.trans (recover C A _)

end
end FromAxioms.PacketLift
