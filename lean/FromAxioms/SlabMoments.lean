import FromAxioms.SlabSpace
import FromAxioms.SlabCutoff
import FromAxioms.TwoTimeLimit

/-!
# Joint continuation through an unbounded time slab

The outer states are arbitrary field products. The middle observable
can be unbounded and have either sign. All three are taken from one
bulk state. The clipping heights go to infinity after the joint lattice
limit. The convergence proved here is in the open complex tube.
-/
namespace FromAxioms.SlabMoments
open Filter Topology BulkSymmetry BulkState ForwardShift SlabSpace
open SlabContraction (Local)
open FieldProducts (Packet ket)
open TwoTimeLimit (height height_pos euclidean)
open ScalarTransfer (Model)
open BulkPackets (clock)
open SmearFourth (Weak)
open scoped InnerProductSpace
noncomputable section
variable {t : ℝ} (ht : Weak t)

structure Window where
  duration : ℝ
  pos : 0 < duration
  f : algebra ht
  g : algebra ht
  start : Local ht f
  finish : Local ht g
  reverse : BulkTransport.Agree ht (T ht (clock duration) (Motion.act ht mirror g)) f

def compose (a b : Motion) : Motion where
  p n := (b.p n).trans (a.p n)
  iso n i j := (a.iso n _ _).trans (b.iso n i j)

theorem comp (a b : Motion) (x : algebra ht) :
    Motion.act ht a (Motion.act ht b x) = Motion.act ht (compose a b) x := rfl

variable {ht} (A : Model ht) (W : Window ht) (u v : Packet)

def block (n : ℕ) : SlabContraction.Map ht :=
  SlabContraction.between ht
    (SlabContraction.scale ht (SlabCutoff.cap_local ht (height_pos n) W.start) (height n)⁻¹)
    (SlabContraction.scale ht (SlabCutoff.cap_local ht (height_pos n) W.finish) (height n)⁻¹)
    (SlabCutoff.unit ht (height_pos n) W.f) (SlabCutoff.unit ht (height_pos n) W.g)
    (clock_size W.duration) (SlabCutoff.reverse ht (height_pos n) W.reverse)

def approx (n : ℕ) (z : ℂ × ℂ) : ℂ :=
  (height n:ℂ) * HeatInsertions.amplitude (ScalarHamiltonian.flow A)
    (ScalarHamiltonian.realTime A) (operator (realization ht) A (block W n))
    (ket A u) (ket A v) z

def outer (s r : ℝ) :=
  T ht (clock W.duration) (translated (ht := ht) v r).val *
    Motion.act ht mirror (translated (ht := ht) u s).val

def moment (s r : ℝ) := (state ht (W.f * outer W u v s r) : ℂ)

theorem match_cut (n : ℕ) (s r : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    approx A W u v n (euclidean s r) =
      (state ht (SlabCutoff.cut ht (height_pos n) W.f * outer W u v s r) : ℂ) := by
  rw [approx,euclidean,HeatInsertions.imaginary,SlabSpace.matrix _ _ _ _ _ hs hr]
  change (height n:ℂ) * (state ht (((height n)⁻¹ • SlabCutoff.cut ht (height_pos n) W.f *
    T ht (clock W.duration) (translated (ht := ht) v r).val) *
      Motion.act ht mirror (translated (ht := ht) u s).val) : ℂ) = _
  rw [mul_assoc,smul_mul_assoc,map_smul,smul_eq_mul,← Complex.ofReal_mul,
    mul_inv_cancel_left₀ (height_pos n).ne',outer]

theorem bounded (s : ℝ) (x : ScalarHamiltonian.K A) :
    ‖(ScalarHamiltonian.flow A).T s x‖ ≤ ‖x‖ := by
  rcases le_total 0 s with h|h
  · exact ScalarBoundary.contraction A s h x
  have q : (ScalarHamiltonian.flow A).T s x = x := by
    apply ComplexOrbit.ext
    · rfl
    · exact Subtype.ext (TransferSupport.initial A h _)
    · exact Subtype.ext (TransferSupport.initial A h _)
  rw [q]

theorem approximation : TwoTimeLimit.Approx (approx A W u v) (moment W u v) := by
  constructor
  · intro n
    exact (HeatInsertions.analytic _ _ (bounded A) (ScalarHamiltonian.generates A)
      _ _ _).const_mul _
  · intro n
    exact continuous_const.mul (HeatInsertions.continuous _ _ (bounded A) _ _ _)
  · refine ⟨‖ket A u‖*(4*‖ket A v‖),by positivity,fun n z => ?_⟩
    rw [approx,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (height_pos n),mul_comm]
    exact mul_le_mul_of_nonneg_right (HeatInsertions.bound _ _ (bounded A) _ _ _
      (by norm_num : (0:ℝ) ≤ 4) (op_bound _ _ _) z) (height_pos n).le
  intro k
  refine ⟨SlabCutoff.factor ht W.f (FieldProducts.obs ht v) (FieldProducts.obs ht u) k,
    Real.sqrt_nonneg _,fun n s r hs hr => ?_⟩
  rw [match_cut A W u v n s r hs hr,moment,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,le_div_iff₀' (pow_pos (height_pos n) k)]
  exact SlabCutoff.uniform ht (height_pos n) W.f (FieldProducts.obs ht v) (FieldProducts.obs ht u)
    k (compose (tick (clock W.duration)) (tick (clock r))) (compose mirror (tick (clock s)))

def value := TwoTimeLimit.value (approx A W u v)

theorem reconstruction :
    DifferentiableOn ℂ (value A W u v) HeatInsertions.tube ∧
    (∀ z ∈ HeatInsertions.tube, Tendsto (fun n => approx A W u v n z) atTop
      (𝓝 (value A W u v z))) ∧
    ∀ s r : ℝ, 0 < s → 0 < r → value A W u v (euclidean s r) = moment W u v s r :=
  TwoTimeLimit.reconstruction (approximation A W u v)

end
end FromAxioms.SlabMoments
