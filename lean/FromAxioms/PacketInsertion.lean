import FromAxioms.PacketJoin

/-!
# A norm error for a clipped scalar insertion

Estimate the loss before projecting back to the scalar Hamiltonian.
Only the inserted packet requires high moments. The state entering
the slab costs one fourth moment independent of the cutoff order.
-/
namespace FromAxioms.PacketInsertion
open BulkState (algebra state)
open BulkSymmetry SlabSpace SlabContraction
open PacketLift PacketJoin
open FieldProducts (Packet obs ket)
open ThreePackets (Fits window)
open ScalarRealTime (insertion)
open TwoTimeLimit (height height_pos)
open ScalarTransfer (Model)
open ScalarHamiltonian (K)
open SmearFourth (Weak)
noncomputable section
variable {t d : ℝ} {ht : Weak t}

theorem rescale (C : Realization ht) (x : domain ht) (r : ℝ) :
    (r:ℂ) • encode C x = encode C (r • x) := by
  apply ComplexOrbit.ext
  · rw [ComplexOrbit.vac_smul]
    change (r:ℂ)*0 = 0
    rw [mul_zero]
  · rw [ComplexOrbit.R_smul]
    change (r:ℂ).re • C.j x - (r:ℂ).im • (0:C.H) = C.j (r • x)
    rw [Complex.ofReal_re,smul_zero,sub_zero,map_smul]
  · rw [ComplexOrbit.J_smul]
    change (r:ℂ).im • C.j x + (r:ℂ).re • (0:C.H) = 0
    rw [Complex.ofReal_im,zero_smul,smul_zero,zero_add]

variable (ht) (m v : Packet) (b : 0 < d) (h : Fits m d)

def stage (n : ℕ) : domain ht :=
  let B := SlabMoments.block (window ht m b h) n
  height n • (⟨B.op (translated v 0).val, B.safe _ (translated v 0).property⟩ : domain ht)

theorem stage_val (n : ℕ) : (stage ht m v b h n).val =
    SlabCutoff.cut ht (height_pos n) (obs ht m) * (translated v d).val := by
  change height n • ((height n)⁻¹ • SlabCutoff.cut ht (height_pos n) (obs ht m) *
    ForwardShift.T ht (BulkPackets.clock d) (translated v 0).val) = _
  rw [start,smul_mul_assoc,smul_smul,mul_inv_cancel₀ (height_pos n).ne',one_smul]
  rfl

variable {ht} (A : Model ht)

theorem compressed (n : ℕ) :
    insertion A m b h n (ket A v) = project (realization ht) A
      (encode (realization ht) (stage ht m v b h n)) := by
  let C := realization ht
  let B := SlabMoments.block (window ht m b h) n
  have j := lifted C A B v le_rfl
  rw [(ScalarHamiltonian.flow A).zero] at j
  change (height n:ℂ) • project C A (lift C A B (ket A v)) = _
  rw [← map_smul,j]
  let x : domain ht := ⟨B.op (translated v 0).val,B.safe _ (translated v 0).property⟩
  exact congrArg (project C A) (rescale C x (height n))

theorem replace {a c : algebra ht} (j : BulkTransport.Agree ht a c) (x : algebra ht) :
    state ht ((x-c)^2) = state ht ((x-a)^2) := by
  have w : BulkTransport.Agree ht (x-a) (x-c) := by
    intro G
    rw [sub_mul,sub_mul,map_sub,map_sub,j]
  simpa only [mul_one] using (power ht w 2 1).symm

theorem weighted {R : ℝ} (p : 0 < R) (x y : algebra ht) (k : ℕ) :
    (R^k)^2 * state ht (((SlabCutoff.cut ht p x - x)*y)^2) ≤
      state ht ((x^(k+1)*y)^2) := by
  rw [← smul_eq_mul,← map_smul]
  apply BulkDistribution.mono
  intro n z
  change (R^k)^2 * ((SlabCutoff.cap R (x.val n z) - x.val n z)*y.val n z)^2 ≤
    (x.val n z ^ (k+1)*y.val n z)^2
  rw [mul_pow,mul_pow,← mul_assoc,← mul_pow,← sq_abs,abs_mul,abs_of_nonneg (pow_nonneg p.le _),
    ← sq_abs ((x.val n z)^(k+1)),abs_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (SlabCutoff.error p _ k) 2) (sq_nonneg _)

theorem growth (n : ℕ) : ‖insertion A m b h n‖ ≤ 4 * height n := by
  unfold insertion
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (height_pos n),mul_comm]
  exact mul_le_mul_of_nonneg_right
    (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (SlabSpace.op_bound _ _ _)) (height_pos n).le

theorem loss (n k : ℕ) :
    height n^k * ‖insertion A m b h n (ket A v) - ket A (join m v d)‖ ≤
      Real.sqrt (state ht ((obs ht m^((k+1)*2))^2) + state ht ((obs ht v^2)^2)) := by
  let C := realization ht
  have p := height_pos n
  have w : state ht (((obs ht m)^(k+1) * (translated v d).val)^2) ≤
      state ht ((obs ht m^((k+1)*2))^2) + state ht ((obs ht v^2)^2) := by
    rw [pow_mul]
    have q := SlabCutoff.product ht (ForwardShift.tick 0) (ForwardShift.tick (BulkPackets.clock d))
      (obs ht m^(k+1)) (obs ht v)
    change state ht ((ForwardShift.T ht 0 _ * (translated v d).val)^2) ≤ _ at q
    rw [ForwardShift.zero] at q
    exact q
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,compressed,← project_packet C A (join m v d),← map_sub]
  refine le_trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _)
    (project_le C A _) 2).trans (dist_le C _ _)) (sq_nonneg _)) ?_
  rw [stage_val,start,replace (combine ht m v b.le),← sub_mul]
  exact (weighted (height_pos n) _ _ k).trans w

end
end FromAxioms.PacketInsertion
