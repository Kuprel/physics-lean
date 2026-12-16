import FromAxioms.PacketInsertion
import FromAxioms.PacketCost
import FromAxioms.HeatWords

/-!
# Scalar packet chains of arbitrary finite length

A list of slabs specifies the middle packets, each with its duration
and the label of the incoming gap on the left. The last gap precedes
the terminal packet. Distinct labels give independent time variables.
The Euclidean target is an actual packet of translated Schwartz fields.
-/
namespace FromAxioms.ScalarChain
open PacketJoin
open BulkState (state)
open FieldProducts (Packet obs ket)
open ScalarTransfer (Model)
open ScalarHamiltonian (flow realTime K)
open ScalarRealTime (insertion)
open TwoTimeLimit (height height_pos height_ge)
open SmearFourth (Weak)
noncomputable section

structure Slab (ι : Type) where
  gap : ι
  fields : Packet
  duration : ℝ
  pos : 0 < duration
  fits : ThreePackets.Fits fields duration

variable {ι : Type} {t : ℝ} {ht : Weak t} (A : Model ht) (j : ι) (v : Packet)

def assemble (s : ι → ℝ) : List (Slab ι) → Packet
  | [] => delay v (s j)
  | a::w => delay (join a.fields (assemble s w) a.duration) (s a.gap)

def operators (n : ℕ) (w : List (Slab ι)) : HeatWords.Word ι (K A) :=
  w.map (fun a => (a.gap,insertion A a.fields a.pos a.fits n)) ++
    [(j,ContinuousLinearMap.id ℂ (K A))]

theorem ops_cons (n : ℕ) (a : Slab ι) (w : List (Slab ι)) :
    operators A j n (a::w) = (a.gap,insertion A a.fields a.pos a.fits n)::operators A j n w :=
  rfl

def vector (w : List (Slab ι)) (n : ℕ) :=
  HeatWords.vector (flow A) (realTime A) (ket A v) (operators A j n w)

def axis (s : ι → ℝ) := fun i => -(s i:ℂ)*Complex.I

theorem start (n : ℕ) (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) :
    vector A j v [] n (axis s) = ket A (assemble j v s []) := by
  unfold vector axis
  rw [HeatWords.imaginary,assemble]
  exact time A v (hs j)

theorem step (a : Slab ι) (w : List (Slab ι)) (n : ℕ) (s : ι → ℝ) :
    vector A j v (a::w) n (axis s) =
      (flow A).T (s a.gap) (insertion A a.fields a.pos a.fits n (vector A j v w n (axis s))) := by
  unfold vector axis
  rw [HeatWords.imaginary,HeatWords.imaginary,ops_cons]
  rfl

variable (ht) in
theorem moments (w : List (Slab ι)) (k : ℕ) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ s : ι → ℝ, state ht ((obs ht (assemble j v s w)^k)^2) ≤ V := by
  induction w generalizing k with
  | nil =>
    exact ⟨_,BulkState.positive ht (obs ht v^k),fun s => (moment ht v (s j) k).le⟩
  | cons a w ih =>
    obtain ⟨V,p,q⟩ := ih (k*2)
    refine ⟨_,add_nonneg (BulkState.positive ht (obs ht a.fields^(k*2))) p,fun s => ?_⟩
    rw [assemble,moment]
    exact (product ht _ _ _ _).trans (add_le_add le_rfl (q s))

theorem operator_cost (w : List (Slab ι)) (n : ℕ) :
    HeatWords.cost (operators A j n w) ≤ (4*height n)^w.length := by
  induction w with
  | nil =>
    rw [List.length_nil,pow_zero]
    change ‖ContinuousLinearMap.id ℂ (K A)‖ * 1 ≤ 1
    rw [mul_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => le_of_eq (one_mul ‖x‖).symm)
  | cons a w ih =>
    rw [ops_cons,HeatWords.cost,List.length_cons,pow_succ']
    apply le_trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
    exact mul_le_mul_of_nonneg_right (PacketInsertion.growth _ _ _ _ _) (by
      have := height_pos n; positivity)

theorem amplify (n : ℕ) (k m : ℕ) (r s : ℝ) (p : 0 ≤ s)
    (h : height n^((m+1)*(k+1)) * s ≤ r) :
    height n^(m*(k+1)) * (4*height n*s) ≤ 4*r := by
  have a : m*(k+1)+1 ≤ (m+1)*(k+1) := by nlinarith
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (height_ge n) a) p
  rw [pow_succ] at b
  linarith only [b,h]

theorem step_error (a : Slab ι) (w : List (Slab ι)) (n : ℕ)
    (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) :
    ‖vector A j v (a::w) n (axis s) - ket A (assemble j v s (a::w))‖ ≤
      4*height n * ‖vector A j v w n (axis s) - ket A (assemble j v s w)‖ +
      ‖insertion A a.fields a.pos a.fits n (ket A (assemble j v s w)) -
        ket A (join a.fields (assemble j v s w) a.duration)‖ := by
  rw [step,assemble,← time A _ (hs a.gap),← map_sub]
  apply (SlabMoments.bounded A _ _).trans
  apply (norm_sub_le_norm_sub_add_norm_sub _ (insertion A a.fields a.pos a.fits n
    (ket A (assemble j v s w))) _).trans
  apply add_le_add _ le_rfl
  rw [← map_sub]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (PacketInsertion.growth _ _ _ _ _) (norm_nonneg _))

theorem rapid (w : List (Slab ι)) (r : ℕ) :
    ∃ C M : ℝ, ∃ d : ℕ, 1 ≤ C ∧ 1 ≤ M ∧
      ∀ (k n : ℕ) (s : ι → ℝ), (∀ i, 0 ≤ s i) →
        height n^(r*(k+1)) * ‖vector A j v w n (axis s) - ket A (assemble j v s w)‖ ≤
          C * TubeGrowth.cost M d k := by
  induction w generalizing r with
  | nil =>
    refine ⟨1,1,0,le_rfl,le_rfl,fun k n s hs => ?_⟩
    rw [start A j v n s hs,sub_self,norm_zero,mul_zero]
    unfold TubeGrowth.cost
    positivity
  | cons a w ih =>
    obtain ⟨C,M,d,c,m,z⟩ := ih (r+1)
    obtain ⟨V,l,hv⟩ := moments (ht := ht) j v w 2
    obtain ⟨B,N,e,b,f,p⟩ := PacketCost.order ht a.fields r V l
    refine ⟨4*C+B,max M N,max d e,by linarith,le_trans m (le_max_left _ _),fun k n s hs => ?_⟩
    have g := (pow_pos (height_pos n) (r*(k+1))).le
    apply (mul_le_mul_of_nonneg_left (step_error A j v a w n s hs) g).trans
    rw [mul_add]
    refine le_trans (add_le_add ?_ ?_) (PacketCost.add
      (by positivity : 0 ≤ 4*C) (by positivity : 0 ≤ B) m f d e k)
    · rw [mul_assoc (4:ℝ) C]
      exact amplify n k r _ _ (norm_nonneg _) (z k n s hs)
    · exact (PacketInsertion.loss a.fields (assemble j v s w) a.pos a.fits A n (r*(k+1))).trans
        ((Real.sqrt_le_sqrt (add_le_add le_rfl (hv s))).trans (p k))

open scoped InnerProductSpace
open Filter Topology

theorem convergence (w : List (Slab ι)) (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) :
    Tendsto (fun n => vector A j v w n (axis s)) atTop (𝓝 (ket A (assemble j v s w))) := by
  obtain ⟨C,M,d,_,_,u⟩ := rapid A j v w 1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    ((tendsto_const_nhds (x := C*TubeGrowth.cost M d 0)).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)))
  apply (le_div_iff₀' (height_pos n)).mpr
  simpa only [zero_add,one_mul,pow_one] using u 0 n s hs

def amplitude (u : Packet) (w : List (Slab ι)) (n : ℕ) (z : ι → ℂ) :=
  ⟪ket A u,vector A j v w n z⟫_ℂ

theorem norm_bound (u : Packet) (w : List (Slab ι)) (n : ℕ) (z : ι → ℂ) :
    ‖amplitude A j v u w n z‖ ≤ ‖ket A u‖ * ((4*height n)^w.length * ‖ket A v‖) := by
  unfold amplitude
  apply (norm_inner_le_norm (𝕜 := ℂ) (ket A u) (vector A j v w n z)).trans
  exact mul_le_mul_of_nonneg_left ((HeatWords.bound (flow A) (realTime A) (SlabMoments.bounded A) (ket A v) (operators A j n w) z).trans
    (mul_le_mul_of_nonneg_right (operator_cost A j w n) (norm_nonneg _))) (norm_nonneg _)

end
end FromAxioms.ScalarChain
