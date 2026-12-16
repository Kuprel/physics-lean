import FromAxioms.SlabContraction

/-!
# Inserting a bounded slab in the scalar representation

Use the larger reflected space for taking products with a bounded
function. Only the incoming and outgoing states evolve. Both evolve
under the previously constructed scalar Hamiltonian.
-/
namespace FromAxioms.SlabSpace
open BulkState PositiveTime SlabContraction ScalarTransfer UniformSpace
open ComplexOrbit TransferSupport
open SmearFourth (Weak)
open scoped InnerProductSpace
noncomputable section
variable {t : ℝ} (ht : Weak t)

@[instance_reducible] def form : PreInnerProductSpace.Core ℝ (domain ht) where
  inner x y := pairing ht x.val y.val
  conj_inner_symm x y := PositiveTime.symm ht y.val x.val
  re_inner_nonneg x := SlabContraction.positive ht x.property
  add_left x y z := by
    change pairing ht (x.val+y.val) z.val = _
    simp only [pairing,add_mul,map_add]
  smul_left x y a := by
    change pairing ht (a • x.val) y.val = a * pairing ht x.val y.val
    simp only [pairing,smul_mul_assoc,map_smul,smul_eq_mul]

structure Reflected {V : Type} [AddCommGroup V] [Module ℝ V]
    (c : PreInnerProductSpace.Core ℝ V) where
  H : Type
  [norm : NormedAddCommGroup H]
  [inner : InnerProductSpace ℝ H]
  [complete : CompleteSpace H]
  j : V →ₗ[ℝ] H
  gram : ∀ x y, ⟪j x,j y⟫_ℝ = c.inner x y

attribute [instance] Reflected.norm Reflected.inner Reflected.complete

def completeReal {V : Type} [AddCommGroup V] [Module ℝ V]
    (c : PreInnerProductSpace.Core ℝ V) : Reflected c := by
  letI : PreInnerProductSpace.Core ℝ V := c
  letI : SeminormedAddCommGroup V :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore c
  exact {
    H := Completion V
    j := (Completion.toComplₗᵢ : V →ₗᵢ[ℝ] Completion V).toLinearMap
    gram := fun x y => Completion.inner_coe x y }

abbrev Realization := Reflected (form ht)
def realization : Realization ht := completeReal (form ht)

variable {ht} (C : Realization ht) (A : Model ht) (B : SlabContraction.Map ht)

def onLocal : domain ht →ₗ[ℝ] C.H :=
  C.j.comp ((B.op.comp (domain ht).subtype).codRestrict (domain ht)
    (fun x => B.safe _ x.property))

def onWords : ScalarTransfer.words ht →ₗ[ℝ] C.H :=
  (onLocal C B).comp (Submodule.inclusion
    (show ScalarTransfer.words ht ≤ domain ht from fun _ p => SlabContraction.words ht p))

theorem norm_words (x : ScalarTransfer.words ht) :
    ‖onWords C B x‖ ≤ 1 * ‖A.j x‖ := by
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,A.gram]
  unfold onWords onLocal
  simp only [LinearMap.comp_apply,C.gram]
  exact B.bounded _ (SlabContraction.words ht x.property)

def vacuum : C.H := onLocal C B ⟨1,SlabContraction.one ht⟩

theorem norm_vacuum : ‖vacuum C B‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [← real_inner_self_eq_norm_sq,one_pow]
  unfold vacuum onLocal
  simp only [LinearMap.comp_apply,C.gram]
  apply (B.bounded 1 (SlabContraction.one ht)).trans
  rw [pairing,one_mul,BulkSymmetry.Motion.state_eq,BulkState.normalized]

def base : A.H →L[ℝ] C.H :=
  @LinearMap.extendOfNorm ℝ ℝ (ScalarTransfer.words ht) A.H C.H _ _ (RingHom.id ℝ)
    (ScalarTransfer.words ht).addCommGroup _ _ (ScalarTransfer.words ht).module _ _ _ _ _
    (onWords C B) A.j

theorem base_j (x : ScalarTransfer.words ht) : base C A B (A.j x) = onWords C B x :=
  @LinearMap.extendOfNorm_eq ℝ ℝ (ScalarTransfer.words ht) A.H C.H _ _ (RingHom.id ℝ)
    (ScalarTransfer.words ht).addCommGroup _ _ (ScalarTransfer.words ht).module _ _ _ _ _
    (onWords C B) A.j A.dense ⟨1,norm_words C A B⟩ x

theorem base_norm (x : A.H) : ‖base C A B x‖ ≤ ‖x‖ := by
  refine A.dense.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro y
  rw [base_j]
  simpa only [one_mul] using norm_words C A B y

def send : ScalarHamiltonian.K A →ₗ[ℂ] ComplexOrbit.Space C.H where
  toFun x := pack 0 ((vac x).re • vacuum C B + base C A B (R x).val)
    ((vac x).im • vacuum C B + base C A B (J x).val)
  map_add' x y := by
    apply ComplexOrbit.ext
    · change (0:ℂ) = 0+0
      rw [add_zero]
    · change (vac (x+y)).re • vacuum C B + base C A B (R (x+y)).val =
        (vac x).re • vacuum C B + base C A B (R x).val +
        ((vac y).re • vacuum C B + base C A B (R y).val)
      simp only [vac_add,Complex.add_re,add_smul,R_add,Submodule.coe_add,map_add]
      abel
    · change (vac (x+y)).im • vacuum C B + base C A B (J (x+y)).val =
        (vac x).im • vacuum C B + base C A B (J x).val +
        ((vac y).im • vacuum C B + base C A B (J y).val)
      simp only [vac_add,Complex.add_im,add_smul,J_add,Submodule.coe_add,map_add]
      abel
  map_smul' a x := by
    apply ComplexOrbit.ext
    · change (0:ℂ) = a*0
      rw [mul_zero]
    · change (vac (a • x)).re • vacuum C B + base C A B (R (a • x)).val =
        a.re • ((vac x).re • vacuum C B + base C A B (R x).val) -
        a.im • ((vac x).im • vacuum C B + base C A B (J x).val)
      simp only [R_smul,vac_smul,Complex.mul_re,Submodule.coe_sub,Submodule.coe_smul,map_sub,map_smul]
      module
    · change (vac (a • x)).im • vacuum C B + base C A B (J (a • x)).val =
        a.im • ((vac x).re • vacuum C B + base C A B (R x).val) +
        a.re • ((vac x).im • vacuum C B + base C A B (J x).val)
      simp only [J_smul,vac_smul,Complex.mul_im,Submodule.coe_add,Submodule.coe_smul,map_add,map_smul]
      module

theorem component (r : ℝ) (x : regular A) :
    ‖r • vacuum C B + base C A B x.val‖^2 ≤ 2*(r^2+‖x‖^2) := by
  have h : ‖r • vacuum C B + base C A B x.val‖ ≤ |r| + ‖x‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ (base_norm C A B _))
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg r) (norm_vacuum C B)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith only [sq_nonneg (|r|-‖x‖),sq_abs r]

theorem estimate (x : ScalarHamiltonian.K A) : ‖send C A B x‖ ≤ 2 * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sqnorm,mul_pow,sqnorm]
  change ‖(0:ℂ)‖^2 + (‖(vac x).re • vacuum C B + base C A B (R x).val‖^2 +
    ‖(vac x).im • vacuum C B + base C A B (J x).val‖^2) ≤ _
  rw [norm_zero,Complex.sq_norm,Complex.normSq_apply]
  linarith only [component C A B (vac x).re (R x),component C A B (vac x).im (J x),
    sq_nonneg (vac x).re,sq_nonneg (vac x).im,sq_nonneg ‖R x‖,sq_nonneg ‖J x‖]

def lift : ScalarHamiltonian.K A →L[ℂ] ComplexOrbit.Space C.H :=
  (send C A B).mkContinuous 2 (estimate C A B)

theorem lift_le (x : ScalarHamiltonian.K A) : ‖lift C A B x‖ ≤ 2 * ‖x‖ := estimate C A B x

open BulkPackets (clock)
open FieldProducts (Packet ket obs)
open ForwardShift (T)

theorem clock_size (s : ℝ) : ForwardShift.Size 0 (clock s) := by
  obtain ⟨c,p⟩ := (ForwardShift.represents (s/2)).plus (ForwardShift.represents (s/2))
  refine ⟨c,?_⟩
  filter_upwards [p] with n h
  exact ⟨h.1,mul_nonneg (Nat.cast_nonneg _) (MassiveGreen.spacing_pos n).le⟩

theorem local_packet (u : Packet) : Local ht (obs ht u) := by
  have p := SlabContraction.words ht (FieldProducts.raw ht u).property
  change Local ht (center ht (obs ht u)) at p
  have a := (domain ht).add_mem p (SlabContraction.scale ht (SlabContraction.one ht)
    (state ht (obs ht u)))
  rw [center,sub_add_cancel] at a
  exact a

def translated (u : Packet) (s : ℝ) : domain ht :=
  ⟨T ht (clock s) (obs ht u),SlabContraction.later ht (local_packet u) (clock_size s)⟩

theorem vector_time (u : Packet) {s : ℝ} (hs : 0 ≤ s) :
    (ScalarHamiltonian.motion A s (FieldProducts.vector A u)).val =
      A.j ⟨T ht (clock s) (center ht (obs ht u)),
        ForwardShift.future ht (clock_size s) (FieldProducts.raw ht u).property⟩ := by
  change P A s (A.j (FieldProducts.raw ht u)) = _
  rcases hs.eq_or_lt with e|p
  · rw [← e,initial A le_rfl]
    apply congrArg A.j
    apply Subtype.ext
    change center ht (obs ht u) = T ht (clock 0) _
    rw [show clock 0 = 0 by ext; simp [clock,ForwardShift.rounded],ForwardShift.zero]
  rw [P,dif_pos p,transfer,A.action]
  rfl

theorem lifted (u : Packet) {s : ℝ} (hs : 0 ≤ s) :
    lift C A B ((ScalarHamiltonian.flow A).T s (ket A u)) =
      pack 0 (onLocal C B (translated u s)) 0 := by
  let w : ScalarTransfer.words ht :=
    ⟨T ht (clock s) (center ht (obs ht u)),
      ForwardShift.future ht (clock_size s) (FieldProducts.raw ht u).property⟩
  let i : domain ht := ⟨1,SlabContraction.one ht⟩
  let v : domain ht := ⟨w.val,SlabContraction.words ht w.property⟩
  have d : state ht (obs ht u) • i + v = translated u s := by
    apply Subtype.ext
    change state ht (obs ht u) • (1 : algebra ht) +
      T ht (clock s) (center ht (obs ht u)) = T ht (clock s) (obs ht u)
    rw [center,map_sub,map_smul,show T ht (clock s) 1 = 1 from rfl,add_sub_cancel]
  change pack 0 (((state ht (obs ht u) : ℂ).re) • vacuum C B +
    base C A B (ScalarHamiltonian.motion A s (FieldProducts.vector A u)).val)
    (((state ht (obs ht u) : ℂ).im) • vacuum C B + base C A B (ScalarHamiltonian.motion A s 0).val) = _
  rw [Complex.ofReal_re,Complex.ofReal_im,zero_smul,zero_add,map_zero,Submodule.coe_zero,map_zero,
    vector_time A u hs,base_j]
  change pack 0 (state ht (obs ht u) • onLocal C B i + onLocal C B v) 0 = _
  rw [← map_smul,← map_add,d]

def operator : ScalarHamiltonian.K A →L[ℂ] ScalarHamiltonian.K A :=
  (ContinuousLinearMap.adjoint (lift C A (skip ht))).comp (lift C A B)

theorem op_bound (x : ScalarHamiltonian.K A) : ‖operator C A B x‖ ≤ 4*‖x‖ := by
  have d : ‖lift C A (skip ht)‖ ≤ 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (lift_le C A (skip ht))
  rw [operator,ContinuousLinearMap.comp_apply]
  apply le_trans (ContinuousLinearMap.le_opNorm _ _)
  rw [LinearIsometryEquiv.norm_map]
  exact (mul_le_mul d (lift_le C A B x) (norm_nonneg _) (by norm_num)).trans_eq (by ring)

theorem matrix (u w : Packet) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    ⟪(ScalarHamiltonian.flow A).T s (ket A u),
      operator C A B ((ScalarHamiltonian.flow A).T r (ket A w))⟫_ℂ =
    (pairing ht (B.op (translated w r).val) (translated u s).val : ℂ) := by
  rw [operator,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    lifted C A (skip ht) u hs,lifted C A B w hr,PositiveTime.symm]
  change ComplexOrbit.form (pack 0 (onLocal C (skip ht) (translated u s)) 0)
    (pack 0 (onLocal C B (translated w r)) 0) = _
  simp only [ComplexOrbit.form,pack,vac,R,J,map_zero,zero_mul,zero_add,inner_zero_left,
    inner_zero_right,add_zero,sub_zero,Complex.ofReal_zero,onLocal,LinearMap.comp_apply,C.gram]
  rfl

end
end FromAxioms.SlabSpace
