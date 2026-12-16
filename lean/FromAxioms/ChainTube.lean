import FromAxioms.ScalarChain
import FromAxioms.FiniteTube

/-!
# Joint complex-time continuation of scalar packet chains

The target on the imaginary axes is the actual limiting Euclidean
moment. The number of independent gap labels and the number of
middle packets are both arbitrary and need not agree.
-/
namespace FromAxioms.ChainTube
open ScalarChain
open FieldProducts (Packet obs back ket)
open ScalarHamiltonian (flow realTime)
open ScalarTransfer (Model)
open TwoTimeLimit (height height_pos height_ge)
open BulkState (state)
open Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {ι : Type} {t : ℝ} {ht : SmearFourth.Weak t} (A : Model ht)
  (j : ι) (v u : Packet) (w : List (Slab ι))

variable (ht) in
def moment (s : ι → ℝ) : ℂ := (state ht (back ht u * obs ht (assemble j v s w)) : ℂ)

theorem identify (s : ι → ℝ) :
    ⟪ket A u,ket A (assemble j v s w)⟫_ℂ = moment ht j v u w s := by
  have a := FieldProducts.matrix A u (assemble j v s w) (s := 0) le_rfl
  rw [(flow A).zero] at a
  have k : FieldProducts.shifted ht (assemble j v s w) 0 = obs ht (assemble j v s w) := by
    unfold FieldProducts.shifted obs
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    ext z
    exact congrArg _ (sub_zero z)
  rwa [k] at a

theorem power (r n : ℕ) : height (r*n) = height n^r := by
  rw [height,height,Nat.mul_comm,pow_mul]

theorem bound :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n z, ‖amplitude A j v u w n z‖ ≤ B*height ((w.length+1)*n) := by
  let B := ‖ket A u‖ * 4^w.length * ‖ket A v‖
  have p : 0 ≤ B := by unfold B; positivity
  refine ⟨1+B,by linarith,fun n z => (norm_bound A j v u w n z).trans ?_⟩
  rw [power,mul_pow]
  calc
    _ = B * height n ^ w.length := by unfold B; ring
    _ ≤ _ := mul_le_mul (by linarith) (pow_le_pow_right₀ (height_ge n) (Nat.le_succ _))
      (pow_nonneg (height_pos n).le _) (by positivity)

variable [Fintype ι]

theorem family : ∃ d : ℕ,
    FiniteTube.Family (amplitude A j v u w) (moment ht j v u w) (w.length+1) d := by
  obtain ⟨C,M,d,c,m,z⟩ := rapid A j v w (w.length+1)
  refine ⟨d,Nat.succ_pos _,fun n => ?_,fun n => ?_,bound A j v u w,
    1+‖ket A u‖*C,M,le_add_of_nonneg_right (by positivity),m,fun k n s hs => ?_⟩
  · exact (innerSL ℂ (ket A u)).differentiable.comp_differentiableOn
      (HeatWords.analytic (flow A) (realTime A) (SlabMoments.bounded A)
        (ScalarHamiltonian.generates A) (ket A v) (operators A j n w))
  · exact (innerSL ℂ (ket A u)).continuous.comp
      (HeatWords.continuous (flow A) (realTime A) (SlabMoments.bounded A)
        (ket A v) (operators A j n w))
  apply (le_div_iff₀' (pow_pos (height_pos _) _)).mpr
  rw [power,← pow_mul,amplitude,← identify A]
  have diff (x y : ScalarHamiltonian.K A) :
      ⟪ket A u,x⟫_ℂ - ⟪ket A u,y⟫_ℂ = ⟪ket A u,x-y⟫_ℂ :=
    (inner_sub_right (𝕜 := ℂ) (ket A u) x y).symm
  rw [diff]
  have e := pow_le_pow_right₀ (height_ge n)
    (Nat.mul_le_mul_left (w.length+1) (Nat.le_succ k))
  refine (mul_le_mul e (norm_inner_le_norm (𝕜 := ℂ) (ket A u) (vector A j v w n (FiniteTube.axis s) -
    ket A (assemble j v s w))) (norm_nonneg _) (pow_pos (height_pos _) _).le).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (z k n s hs) (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.sqrt_nonneg _)

def continuation := FiniteTube.value (amplitude A j v u w)

theorem holomorphic : DifferentiableOn ℂ (continuation A j v u w) (HeatWords.domain ι) := by
  obtain ⟨_,h⟩ := family A j v u w
  exact FiniteTube.analytic h

theorem euclidean (s : ι → ℝ) (hs : ∀ i, 0 < s i) :
    continuation A j v u w (axis s) = moment ht j v u w s := by
  obtain ⟨_,h⟩ := family A j v u w
  have p : axis s ∈ HeatWords.domain ι := by
    intro i
    simp [HeatBoundary.lower,axis,hs i]
  rw [← identify A]
  exact tendsto_nhds_unique (FiniteTube.converges h p)
    ((innerSL ℂ (ket A u)).continuous.continuousAt.tendsto.comp
      (convergence A j v w s (fun i => (hs i).le)))

end
end FromAxioms.ChainTube
