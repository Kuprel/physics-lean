import FromAxioms.SliceInsertion
import FromAxioms.ChainTube

/-!
# Chains of sharp insertions

An absent label gives exactly zero separation. In particular the first
insertion need not be preceded by heat evolution. The estimates below
are independent of all labels and of the length of every heat interval.
-/
namespace FromAxioms.SliceChain
open SliceInsertion (Ball atZero op)
open SliceSources (Source)
open SliceLift (ket)
open BulkDistribution (Test)
open BulkState (state)
open ScalarHamiltonian (flow realTime vacuum K)
open ScalarTransfer (Model)
open TwoTimeLimit (height height_pos height_ge)
open FiniteTube (axis)
open SmearFourth (Weak)
open Filter Topology
noncomputable section
variable {ι : Type} {t R : ℝ} {ht : Weak t}

abbrev Letter (ι : Type) := Option ι × Test
abbrev Word (ι : Type) := List (Letter ι)

def fill {E : Type} [Zero E] (x : ι → E) : Option ι → E
  | none => 0
  | some i => x i

theorem nonneg {s : ι → ℝ} (p : ∀ i, 0 ≤ s i) (i : Option ι) : 0 ≤ fill s i := by
  cases i with
  | none => exact le_rfl
  | some i => exact p i

def Sized (R : ℝ) (w : Word ι) := ∀ a ∈ w, Ball R a.2

theorem sized_cons {a : Letter ι} {w : Word ι} (h : Sized R (a::w)) :
    Ball R a.2 ∧ Sized R w :=
  ⟨h a (List.mem_cons_self ..), fun b p => h b (List.mem_cons_of_mem _ p)⟩

variable (ht) in
def assemble (s : ι → ℝ) : Word ι → Source ht
  | [] => SliceSources.unit ht
  | a::w => SliceSources.delay ht (SliceSources.mul ht (atZero ht a.2) (assemble s w))
      (show 0 ≤ max 0 (fill s a.1) from le_max_left _ _)

variable (ht) in
theorem assemble_cons (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) (a : Letter ι) (w : Word ι) :
    assemble ht s (a::w) =
      SliceSources.delay ht (SliceSources.mul ht (atZero ht a.2) (assemble ht s w))
        (nonneg hs a.1) := by
  simp only [assemble,max_eq_right (nonneg hs a.1)]

variable (A : Model ht)

def operators (n : ℕ) (w : Word ι) : HeatWords.Word (Option ι) (K A) :=
  w.map (fun a => (a.1,op a.2 A n))

def vector (w : Word ι) (n : ℕ) (z : ι → ℂ) :=
  HeatWords.vector (flow A) (realTime A) (vacuum A) (operators A n w) (fill z)

theorem step (a : Letter ι) (w : Word ι) (n : ℕ) (z : ι → ℂ) :
    vector A (a::w) n z = HeatWords.evolve (flow A) (realTime A) (fill z a.1)
      (op a.2 A n (vector A w n z)) := rfl

theorem imaginary (a : Letter ι) (w : Word ι) (n : ℕ) (s : ι → ℝ) :
    vector A (a::w) n (axis s) = (flow A).T (fill s a.1) (op a.2 A n (vector A w n (axis s))) := by
  have e : fill (axis s) = axis (fill s) := by
    funext i
    cases i <;> simp [axis,fill]
  unfold vector
  rw [e]
  unfold axis
  rw [HeatWords.imaginary,HeatWords.imaginary]
  rfl

theorem operator_cost (w : Word ι) (n : ℕ) :
    HeatWords.cost (operators A n w) ≤ (4*height n)^w.length := by
  induction w with
  | nil => simp [operators,HeatWords.cost]
  | cons a w ih =>
    change ‖op a.2 A n‖ * HeatWords.cost (operators A n w) ≤ _
    rw [List.length_cons,pow_succ']
    apply le_trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
    exact mul_le_mul_of_nonneg_right (SliceInsertion.growth _ _ _) (by
      have := height_pos n; positivity)

theorem bound (w : Word ι) (n : ℕ) (z : ι → ℂ) :
    ‖vector A w n z‖ ≤ 4^w.length * height ((w.length+1)*n) := by
  have u : ‖vacuum A‖ = 1 := ComplexOrbit.unit _
  refine (HeatWords.bound (flow A) (realTime A) (SlabMoments.bounded A) (vacuum A)
    (operators A n w) (fill z)).trans ?_
  rw [u,mul_one,ChainTube.power]
  refine (operator_cost A w n).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (height_ge n) (Nat.le_succ _)) (by positivity)

theorem continuous (w : Word ι) (n : ℕ) : Continuous (vector A w n) := by
  apply (HeatWords.continuous (flow A) (realTime A) (SlabMoments.bounded A)
    (vacuum A) (operators A n w)).comp
  apply continuous_pi
  intro i
  cases i with
  | none => exact continuous_const
  | some i => exact continuous_apply i

theorem analytic [Fintype ι] (w : Word ι) (n : ℕ) :
    DifferentiableOn ℂ (vector A w n) (HeatWords.domain ι) := by
  suffices ∀ z ∈ HeatWords.domain ι, DifferentiableAt ℂ (vector A w n) z from
    fun z hz => (this z hz).differentiableWithinAt
  intro z hz
  induction w with
  | nil => exact differentiableAt_const _
  | cons a w ih =>
    have d := (op a.2 A n).differentiableAt.comp z ih
    obtain ⟨i,f⟩ := a
    cases i with
    | none =>
      exact (HeatWords.evolve (flow A) (realTime A) 0).differentiableAt.comp z d
    | some i =>
      have g : DifferentiableAt ℂ (fun y : ι → ℂ => (y i,op f A n (vector A w n y))) z :=
        (differentiableAt_apply i z).prodMk d
      have h := (HeatWords.joint (flow A) (realTime A) (SlabMoments.bounded A)
        (ScalarHamiltonian.generates A) (z i,op f A n (vector A w n z)) (hz i)).comp z g
      exact h

theorem step_error (a : Letter ι) (w : Word ι) (n : ℕ)
    (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) :
    ‖vector A (a::w) n (axis s) - ket A (assemble ht s (a::w))‖ ≤
      4*height n * ‖vector A w n (axis s) - ket A (assemble ht s w)‖ +
      ‖op a.2 A n (ket A (assemble ht s w)) -
        ket A (SliceSources.mul ht (atZero ht a.2) (assemble ht s w))‖ := by
  rw [imaginary,assemble_cons ht s hs,← SliceLift.advance,← map_sub]
  apply (SlabMoments.bounded A _ _).trans
  apply (norm_sub_le_norm_sub_add_norm_sub _ (op a.2 A n (ket A (assemble ht s w))) _).trans
  apply add_le_add _ le_rfl
  rw [← map_sub]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (SliceInsertion.growth _ _ _) (norm_nonneg _))

variable (ht) in
theorem moments (R : ℝ) (l k : ℕ) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ (w : Word ι), w.length = l → Sized R w → ∀ s : ι → ℝ,
      state ht (((assemble ht s w).val^k)^2) ≤ V := by
  induction l generalizing k with
  | zero =>
    refine ⟨1,zero_le_one,fun w h _ s => ?_⟩
    rw [List.length_eq_zero_iff.mp h,assemble]
    change state ht (((1 : BulkState.algebra ht)^k)^2) ≤ _
    rw [one_pow,one_pow,BulkState.normalized]
  | succ l ih =>
    obtain ⟨V,p,q⟩ := ih (k*2)
    let B := 2 * (SliceInsertion.N t R * ((k*2:ℕ):ℝ))^(k*2)
    have b : 0 ≤ B := by have := SliceInsertion.npos t R; unfold B; positivity
    refine ⟨B+V,add_nonneg b p,fun w h r s => ?_⟩
    cases w with
    | nil => simp at h
    | cons a w =>
      rw [List.length_cons,Nat.succ.injEq] at h
      rw [assemble,SliceSources.moment]
      exact (SliceSources.moments ht _ _ _).trans (add_le_add
        (SliceInsertion.moments ht a.2 (sized_cons r).1 _) (q w h (sized_cons r).2 s))

theorem rapid (R : ℝ) (l r : ℕ) :
    ∃ C M : ℝ, ∃ d : ℕ, 1 ≤ C ∧ 1 ≤ M ∧ ∀ w : Word ι, w.length = l → Sized R w →
      ∀ (k n : ℕ) (s : ι → ℝ), (∀ i, 0 ≤ s i) →
        height n^(r*(k+1)) * ‖vector A w n (axis s) - ket A (assemble ht s w)‖ ≤
          C * TubeGrowth.cost M d k := by
  induction l generalizing r with
  | zero =>
    refine ⟨1,1,0,le_rfl,le_rfl,fun w h _ k n s hs => ?_⟩
    rw [List.length_eq_zero_iff.mp h,assemble,SliceLift.vacuum]
    change _ * ‖vacuum A - vacuum A‖ ≤ _
    rw [sub_self,norm_zero,mul_zero]
    unfold TubeGrowth.cost
    positivity
  | succ l ih =>
    obtain ⟨C,M,d,c,m,z⟩ := ih (r+1)
    obtain ⟨V,hv,v⟩ := moments (ι := ι) ht R l 2
    obtain ⟨B,N,e,b,f,p⟩ := SliceInsertion.order ht R r V hv
    refine ⟨4*C+B,max M N,max d e,by linarith,le_trans m (le_max_left _ _),
      fun w h a k n s hs => ?_⟩
    cases w with
    | nil => simp at h
    | cons j w =>
      rw [List.length_cons,Nat.succ.injEq] at h
      obtain ⟨u,y⟩ := sized_cons a
      have g := (pow_pos (height_pos n) (r*(k+1))).le
      apply (mul_le_mul_of_nonneg_left (step_error A j w n s hs) g).trans
      rw [mul_add]
      refine le_trans (add_le_add ?_ ?_) (PacketCost.add
        (by positivity : 0 ≤ 4*C) (by positivity : 0 ≤ B) m f d e k)
      · rw [mul_assoc (4:ℝ) C]
        exact ScalarChain.amplify n k r _ _ (norm_nonneg _) (z w h y k n s hs)
      · exact (SliceInsertion.loss j.2 A n (r*(k+1)) (assemble ht s w)).trans
          ((Real.sqrt_le_sqrt (add_le_add le_rfl (v w h y s))).trans (p j.2 u k))

end
end FromAxioms.SliceChain
