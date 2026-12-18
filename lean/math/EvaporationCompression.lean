import math.EvaporationSpectator

/-!
# Distinguishing vectors on two orthogonal copies

Compress a vector on a doubled Hilbert space to a linear combination
of its two components. If the vectors determine different rays, there
is a contractive compression that separates their matrix elements.
The block operators implement the compression on any isometric copy.
-/

namespace Theory.EvaporationReadability
open Filter EvaporationCopies EvaporationTag EvaporationCollapse EvaporationField EvaporationGeometry
open EvaporationInput EvaporationReadout EvaporationDynamics EvaporationOrder
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]
    {J : ℕ → Type} [∀ n, Fintype (J n)] {S : Setup H K J}

section Blocks
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (Q : F ≃ₗᵢ[ℂ] Both E)

def block (b c : Bool) (A : E →L[ℂ] E) : F →L[ℂ] F :=
  (select Q b).toContinuousLinearMap ∘L A ∘L (select Q c).toContinuousLinearMap.adjoint

theorem extract (c : Bool) (x : F) :
    (select Q c).toContinuousLinearMap.adjoint x = Q x c := by
  refine ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪select Q c y,x⟫_ℂ = _
  rw [← Q.inner_map_map,select_apply,PiLp.inner_apply,Fintype.sum_bool]
  cases c <;> simp [put_eq,put_ne]

theorem block_apply (b c : Bool) (A : E →L[ℂ] E) (x : F) :
    block Q b c A x = select Q b (A (Q x c)) := by
  rw [block,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,extract]
  rfl

theorem block_comp (b c d : Bool) (A B : E →L[ℂ] E) :
    block Q b c A ∘L block Q c d B = block Q b d (A ∘L B) := by
  ext x
  rw [ContinuousLinearMap.comp_apply,block_apply,block_apply,select_apply,put_eq,block_apply]
  rfl

theorem block_adjoint (b c : Bool) (A : E →L[ℂ] E) :
    (block Q b c A).adjoint = block Q c b A.adjoint := by
  simp only [block,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]
  rfl

theorem block_norm (b c : Bool) (A : E →L[ℂ] E) : ‖block Q b c A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [block_apply,LinearIsometry.norm_map]
  refine (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (PiLp.norm_apply_le (Q x) c).trans_eq (Q.norm_map _)

def flip (z : ℂ) : F →L[ℂ] F :=
  z • block Q false true 1 + conj z • block Q true false 1

theorem flip_real (z : ℂ) : IsSelfAdjoint (flip Q z) := by
  change (flip Q z).adjoint = _
  simp only [flip,map_add,map_smulₛₗ,block_adjoint,ContinuousLinearMap.adjoint_one,
    starRingEnd_self_apply]
  exact add_comm _ _

def mixed (A B : E →L[ℂ] E) (z : ℂ) : F →L[ℂ] F :=
  block Q false false A + block Q true true B + flip Q z

theorem mixed_real {A B : E →L[ℂ] E} (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (z : ℂ) : IsSelfAdjoint (mixed Q A B z) := by
  change A.adjoint = A at ha
  change B.adjoint = B at hb
  apply IsSelfAdjoint.add _ (flip_real Q z)
  change (_ + _ : F →L[ℂ] F).adjoint = _
  rw [map_add,block_adjoint,block_adjoint,ha,hb]

theorem mixed_left (A B : E →L[ℂ] E) (z : ℂ) (x : E) :
    Q (mixed Q A B z (select Q false x)) false = A x ∧
    Q (mixed Q A B z (select Q true x)) true = B x := by
  simp [mixed,flip,block_apply,select_apply,put_eq,put_ne]

end Blocks

section Distinction
omit [CompleteSpace H]

def Different (u v : H) : Prop :=
  ∃ x y : H, ⟪x,u⟫_ℂ * ⟪u,y⟫_ℂ ≠ ⟪x,v⟫_ℂ * ⟪v,y⟫_ℂ

def combine (c d : ℂ) (ψ : Both H) : H := c • ψ false + d • ψ true

/-- Two distinct rays on the doubled input give distinct
unnormalized pure operators after some two-component contraction. -/
theorem compression {ψ χ : Both H} (hψ : ‖ψ‖ = 1)
    (hne : ¬ ∃ c : ℂ, χ = c • ψ) :
    ∃ c d, Different (combine c d ψ) (combine c d χ) := by
  by_contra! hh
  have hu (c d : ℂ) (x y : H) :
      ⟪x,combine c d ψ⟫_ℂ * ⟪combine c d ψ,y⟫_ℂ =
        ⟪x,combine c d χ⟫_ℂ * ⟪combine c d χ,y⟫_ℂ :=
    Classical.byContradiction fun h => hh c d ⟨x,y,h⟩
  have h (x y : H) (b e : Bool) :
      ⟪x,ψ b⟫_ℂ * ⟪ψ e,y⟫_ℂ = ⟪x,χ b⟫_ℂ * ⟪χ e,y⟫_ℂ := by
    have h₀ := hu 1 0 x y
    have h₁ := hu 0 1 x y
    have ha := hu 1 1 x y
    have hi := hu 1 Complex.I x y
    simp only [combine,zero_smul,one_smul,add_zero,zero_add,inner_add_right,inner_add_left,
      inner_smul_right,inner_smul_left,Complex.conj_I] at h₀ h₁ ha hi
    have hi' :
        ⟪x,ψ true⟫_ℂ * ⟪ψ false,y⟫_ℂ - ⟪x,ψ false⟫_ℂ * ⟪ψ true,y⟫_ℂ =
        ⟪x,χ true⟫_ℂ * ⟪χ false,y⟫_ℂ - ⟪x,χ false⟫_ℂ * ⟪χ true,y⟫_ℂ := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      linear_combination hi - h₀ + Complex.I ^ 2 * h₁
    cases b <;> cases e
    · exact h₀
    · linear_combination (ha - h₀ - h₁ - hi') / 2
    · linear_combination (ha - h₀ - h₁ + hi') / 2
    · exact h₁
  apply hne
  have he : ψ = ⟪χ,ψ⟫_ℂ • χ := by
    refine ext_inner_left ℂ fun y => ?_
    have hp : ⟪ψ,ψ⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K,hψ,RCLike.ofReal_one,one_pow]
    rw [inner_smul_right,mul_comm,← mul_one ⟪y,ψ⟫_ℂ,← hp]
    simp only [PiLp.inner_apply,Fintype.sum_bool,add_mul,mul_add,h]
  have hn : ⟪χ,ψ⟫_ℂ ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at he
    simp [he] at hψ
  exact ⟨(⟪χ,ψ⟫_ℂ)⁻¹,by nth_rw 2 [he]; rw [inv_smul_smul₀ hn]⟩

end Distinction

omit [CompleteSpace H] in
theorem bounded_compression {ψ χ : Both H} (hψ : ‖ψ‖ = 1)
    (hne : ¬ ∃ c : ℂ, χ = c • ψ) :
    ∃ c d, ‖c‖ + ‖d‖ ≤ 1 ∧ Different (combine c d ψ) (combine c d χ) := by
  obtain ⟨c,d,x,y,hh⟩ := compression hψ hne
  let r := ‖c‖ + ‖d‖ + 1
  have hr : 0 < r := by dsimp [r]; positivity
  let g := (r : ℂ)⁻¹
  have hg : g ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
  have he (v : Both H) : combine (g*c) (g*d) v = g • combine c d v := by
    simp only [combine,smul_add,smul_smul]
  refine ⟨g*c,g*d,?_,x,y,fun h => hh ?_⟩
  · rw [norm_mul,norm_mul,← mul_add,show ‖g‖ = r⁻¹ by simp [g,abs_of_pos hr]]
    exact (inv_mul_le_iff₀ hr).mpr (by rw [mul_one]; exact le_add_of_nonneg_right zero_le_one)
  · simp only [he,inner_smul_left,inner_smul_right] at h
    rw [mul_mul_mul_comm,mul_mul_mul_comm g _ (conj g) _] at h
    exact mul_left_cancel₀ (mul_ne_zero hg (by simpa using hg : conj g ≠ 0)) h

section Compression
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (Q : F ≃ₗᵢ[ℂ] Both E)

def compress (c d : ℂ) : F →L[ℂ] F :=
  c • block Q false false 1 + d • block Q false true 1

theorem compress_apply (c d : ℂ) (x : F) :
    compress Q c d x = select Q false (combine c d (Q x)) := by
  simp only [compress,add_apply,smul_apply,block_apply,
    one_apply_eq_self,combine,map_add,map_smul]

theorem norm_compress {c d : ℂ} (hc : ‖c‖ + ‖d‖ ≤ 1) : ‖compress Q c d‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [compress_apply,LinearIsometry.norm_map,combine]
  have hb (z : ℂ) (b) : ‖z • (Q x b)‖ ≤ ‖z‖ * ‖x‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le (Q x) b).trans_eq (Q.norm_map _))
      (norm_nonneg _)
  refine (norm_add_le _ _).trans ((add_le_add (hb c _) (hb d _)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

theorem norm_test {c d : ℂ} (hc : ‖c‖ + ‖d‖ ≤ 1) {M : E →L[ℂ] E} (hm : ‖M‖ ≤ 1) :
    ‖(compress Q c d).adjoint ∘L (duplicate Q M ∘L compress Q c d)‖ ≤ 1 := by
  have bound {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {B : F →L[ℂ] F}
      (hb : ‖B‖ ≤ 1) (x : F) : ‖B x‖ ≤ ‖x‖ :=
    (B.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hb)
  have ht := norm_compress Q hc
  have he : ‖(compress Q c d).adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact ht
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,one_mul]
  refine (bound he _).trans ((le_trans ?_ (bound ht x)))
  rw [compress_apply,duplicate_select,LinearIsometry.norm_map,LinearIsometry.norm_map]
  exact bound hm _

end Compression

end
end Theory.EvaporationReadability
