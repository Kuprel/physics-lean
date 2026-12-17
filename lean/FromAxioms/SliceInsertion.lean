import FromAxioms.SliceLift
import FromAxioms.PacketCost

/-!
# Cutoff operators for the time-zero field

At the wall the reflection condition holds at every cutoff. The tail
estimate costs only a fourth moment of the incoming source. The other
constant is uniform on the unit ball of spatial profiles.
-/
namespace FromAxioms.SliceInsertion
open BulkState (algebra state)
open BulkDistribution (Test)
open SliceSections (sectionAt)
open SliceSources (Source data)
open SlabSpace SlabContraction
open ScalarTransfer (Model)
open ScalarHamiltonian (K)
open PacketLift (project encode)
open SliceLift (ket)
open TwoTimeLimit (height height_pos)
open SmearFourth (Weak)
noncomputable section
variable {t : ℝ} (ht : Weak t) (f : Test)

def atZero := SliceSources.atom ht f (s := 0) le_rfl

theorem fixed : BulkTransport.Agree ht (ForwardShift.T ht 0
    (BulkSymmetry.Motion.act ht BulkSymmetry.mirror (atZero ht f).val)) (atZero ht f).val := by
  rw [ForwardShift.zero]
  change BulkTransport.Agree ht
    (BulkSymmetry.Motion.act ht BulkSymmetry.mirror (SliceField.field ht 0 (sectionAt 0 f))) _
  rw [SliceMotion.fixed]
  exact fun _ => rfl

theorem small : ForwardShift.Size 0 0 := ⟨0,Filter.Eventually.of_forall fun _ => by simp⟩

def block (n : ℕ) : SlabContraction.Map ht :=
  between ht
    (scale ht (SlabCutoff.cap_local ht (height_pos n) (atZero ht f).support) (height n)⁻¹)
    (scale ht (SlabCutoff.cap_local ht (height_pos n) (atZero ht f).support) (height n)⁻¹)
    (SlabCutoff.unit ht (height_pos n) (atZero ht f).val)
    (SlabCutoff.unit ht (height_pos n) (atZero ht f).val)
    small (SlabCutoff.reverse ht (height_pos n) (fixed ht f))

def stage (n : ℕ) (x : Source ht) : domain ht :=
  height n • SliceLift.push (block ht f n) (data ht x)

theorem stage_val (n : ℕ) (x : Source ht) : (stage ht f n x).val =
    SlabCutoff.cut ht (height_pos n) (atZero ht f).val * x.val := by
  change height n • ((height n)⁻¹ • SlabCutoff.cut ht (height_pos n) (atZero ht f).val *
    ForwardShift.T ht 0 x.val) = _
  rw [ForwardShift.zero,smul_mul_assoc,smul_smul,mul_inv_cancel₀ (height_pos n).ne',one_smul]

variable {ht} (A : Model ht)

def op (n : ℕ) : K A →L[ℂ] K A :=
  (height n : ℂ) • operator (realization ht) A (block ht f n)

theorem growth (n : ℕ) : ‖op f A n‖ ≤ 4 * height n := by
  unfold op
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (height_pos n),mul_comm]
  exact mul_le_mul_of_nonneg_right
    (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (op_bound _ _ _)) (height_pos n).le

theorem compressed (n : ℕ) (x : Source ht) :
    op f A n (ket A x) = project (realization ht) A (encode (realization ht) (stage ht f n x)) := by
  let C := realization ht
  let B := block ht f n
  change (height n:ℂ) • project C A (lift C A B (ket A x)) = _
  rw [← map_smul,SliceLift.lift_source]
  exact congrArg (project C A) (PacketInsertion.rescale C _ _)

theorem loss (n k : ℕ) (x : Source ht) :
    height n^k * ‖op f A n (ket A x) - ket A (SliceSources.mul ht (atZero ht f) x)‖ ≤
      Real.sqrt (state ht (((atZero ht f).val^((k+1)*2))^2) + state ht ((x.val^2)^2)) := by
  let C := realization ht
  have w : state ht (((atZero ht f).val^(k+1)*x.val)^2) ≤
      state ht (((atZero ht f).val^((k+1)*2))^2) + state ht ((x.val^2)^2) := by
    rw [pow_mul]
    have q := SlabCutoff.product ht (ForwardShift.tick 0) (ForwardShift.tick 0)
      ((atZero ht f).val^(k+1)) x.val
    change state ht ((ForwardShift.T ht 0 _ * ForwardShift.T ht 0 _ )^2) ≤ _ at q
    rw [ForwardShift.zero,ForwardShift.zero] at q
    exact q
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,compressed,ket,← map_sub]
  refine le_trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _)
    (PacketLift.project_le C A _) 2).trans (PacketLift.dist_le C _ _)) (sq_nonneg _)) ?_
  change _ * state ht (((stage ht f n x).val - (atZero ht f).val*x.val)^2) ≤ _
  rw [stage_val,← sub_mul]
  exact (PacketInsertion.weighted (height_pos n) _ _ k).trans w

def Ball (R : ℝ) (f : Test) := ‖sectionAt 0 f‖ ≤ R

def N (t R : ℝ) := max 1 (8 * SliceMoments.K t R)
theorem npos (t R : ℝ) : 1 ≤ N t R := le_max_left _ _

variable (ht) in
theorem moments {R : ℝ} (p : Ball R f) (k : ℕ) :
    state ht (((atZero ht f).val^k)^2) ≤ 2*(N t R*k)^k := by
  have h : 0 ≤ SliceMoments.K t R := by
    have := ht.1
    have b : 0 ≤ R := (norm_nonneg _).trans p
    unfold SliceMoments.K SliceMoments.cost
    positivity
  have b : SliceMoments.All R (SliceField.sample (sectionAt 0 f)) := by
    intro n j
    exact (SliceField.bounded _ n j).trans
      (mul_le_mul_of_nonneg_left p (BulkDistribution.wp _).le)
  have a : ((2:ℝ)^k)^2 * PowerClustering.gauss (SliceMoments.K t R) (k*2) ≤
      (N t R*k)^k := by
    refine (mul_le_mul_of_nonneg_left (PacketMoments.gaussian h k) (sq_nonneg _)).trans ?_
    rw [← pow_mul,mul_comm k, pow_mul,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have c : 8 * SliceMoments.K t R ≤ N t R := le_max_right _ _
    linarith only [mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α := ℝ) k)]
  have u : state ht (((atZero ht f).val^k)^2) ≤ SliceMoments.moment t R k :=
    SliceMoments.moments ht (BulkTransport.round 0) b k
  apply u.trans
  rw [SliceMoments.moment,mul_add,two_mul]
  exact add_le_add a a

variable (ht) in
theorem order (R : ℝ) (a : ℕ) (V : ℝ) (v : 0 ≤ V) :
    ∃ C M : ℝ, ∃ d : ℕ, 1 ≤ C ∧ 1 ≤ M ∧ ∀ (f : Test), Ball R f → ∀ k : ℕ,
      Real.sqrt (state ht (((atZero ht f).val^((a*(k+1)+1)*2))^2) + V) ≤
        C * TubeGrowth.cost M d k := by
  let M := N t R*((a+1:ℝ)*2)
  let d := (a+1)*2
  have p := npos t R
  have n : 0 ≤ N t R := zero_le_one.trans p
  have q : 1 ≤ M := one_le_mul_of_one_le_of_one_le p (by linarith [Nat.cast_nonneg (α := ℝ) a])
  refine ⟨Real.sqrt (2+V), M, d, ?_, q, fun g b k => ?_⟩
  · simpa using Real.sqrt_le_sqrt (show 1 ≤ 2+V by linarith)
  let j := (a*(k+1)+1)*2
  have u : j ≤ d*(k+1) := by unfold j d; nlinarith
  have h : 1 ≤ M*(k+1:ℝ) := one_le_mul_of_one_le_of_one_le q (by simp)
  have z : N t R*j ≤ M*(k+1:ℝ) := by
    unfold M
    rw [mul_assoc (N t R)]
    exact mul_le_mul_of_nonneg_left (by unfold d at u; exact_mod_cast u) (by linarith)
  rw [TubeGrowth.cost,← Real.sqrt_mul (by positivity),add_mul (2:ℝ) V]
  apply Real.sqrt_le_sqrt
  refine add_le_add ((moments ht g b j).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))) (le_mul_of_one_le_right v (one_le_pow₀ h))
  exact (pow_le_pow_left₀ (by positivity) z _).trans (pow_le_pow_right₀ h u)

end
end FromAxioms.SliceInsertion
