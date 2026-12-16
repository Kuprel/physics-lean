import FromAxioms.GreedyPacking
import FromAxioms.ConditionalTypical

/-!
# Memoryless classical inputs and the joint output space

Build conditional spectral projections in the product eigenbasis appropriate
to each word. The average state has a different typical subspace. Its
eigenvalue bound controls every projection contained in that subspace.
-/
namespace FromAxioms.ChannelWords
open Matrix Schumacher GreedyPacking ConditionalTypical Holevo
open scoped ComplexOrder
noncomputable section

variable {X D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
local notation "Op" => Matrix D D ℂ

def tensor (W : X → Op) (x : Word X n) : Matrix (Word D n) (Word D n) ℂ :=
  Matrix.of fun y z => ∏ i, W (x i) (y i) (z i)

variable {W : X → Matrix D D ℂ}

omit [DecidableEq D] in
theorem tensor_mul (A B : X → Op) (x : Word X n) :
    tensor (fun i => A i * B i) x = tensor A x * tensor B x := by
  ext y z
  simp only [tensor,of_apply,Matrix.mul_apply]
  rw [Fintype.prod_sum (fun i t => A (x i) (y i) t * B (x i) t (z i))]
  simp only [Finset.prod_mul_distrib]

omit [DecidableEq D] [Fintype D] in
theorem tensor_star (A : X → Op) (x : Word X n) :
    tensor (fun i => (A i)ᴴ) x = (tensor A x)ᴴ := by
  ext y z
  simp [tensor]

omit [Fintype D] in
theorem tensor_one (x : Word X n) :
    tensor (fun _ => (1:Op)) x = 1 := by
  ext y z
  simp [tensor,one_apply,Finset.prod_ite_zero,funext_iff]

omit [Fintype D] in
theorem tensor_diag (q : X → D → ℝ) (x : Word X n) :
    tensor (fun i => spectrum (q i)) x = spectrum (cond q x) := by
  ext y z
  simp [tensor,Schumacher.spectrum,diagonal_apply,Finset.prod_ite_zero,funext_iff,ConditionalTypical.cond]

omit [DecidableEq D] [Fintype D] in
theorem tensor_average [Fintype X] (W : X → Op) (p : X → ℝ) (n : ℕ) :
    average (fun x : Word X n => prob p x) (fun x => tensor W x) =
      copies (average p W) n := by
  ext y z
  simp only [average, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, tensor,
    of_apply, copies, prob, Complex.ofReal_prod]
  rw [Fintype.prod_sum (fun i t => (p t:ℂ) * W t (y i) (z i))]
  simp only [Finset.prod_mul_distrib]

omit [DecidableEq D] in
theorem tensor_trace (ht : ∀ i, (W i).trace = 1) (x : Word X n) :
    (tensor W x).trace = 1 := by
  simpa only [tensor,trace,diag_apply,of_apply,show ∀ i, ∑ j, W i j j = 1 from ht,
    Finset.prod_const_one] using (Fintype.prod_sum (fun i j => W (x i) j j)).symm

def eigen (hw : ∀ i, (W i).PosSemidef) (i : X) := (hw i).isHermitian.eigenvalues

def rotation (hw : ∀ i, (W i).PosSemidef) (i : X) :=
  (hw i).isHermitian.eigenvectorUnitary.val

theorem form (hw : ∀ i, (W i).PosSemidef) (x : Word X n) :
    let U := tensor (rotation hw) x
    Uᴴ * U = 1 ∧ tensor W x = U * spectrum (cond (eigen hw) x) * Uᴴ := by
  have u : ∀ i, (rotation hw i)ᴴ * rotation hw i = 1 :=
    fun i => Unitary.coe_star_mul_self (hw i).isHermitian.eigenvectorUnitary
  have h : W = fun i => rotation hw i * spectrum (eigen hw i) * (rotation hw i)ᴴ :=
    funext fun i => (hw i).isHermitian.spectral_theorem
  dsimp only
  constructor
  · rw [← tensor_star, ← tensor_mul]
    simp_rw [u,tensor_one]
  · conv_lhs => rw [h]
    rw [tensor_mul,tensor_mul,tensor_star,tensor_diag]

theorem tensor_pos (hw : ∀ i, (W i).PosSemidef) (x : Word X n) :
    (tensor W x).PosSemidef := by
  rw [(form hw x).2]
  apply PosSemidef.mul_mul_conjTranspose_same
  exact posSemidef_diagonal_iff.mpr fun y => by
    exact_mod_cast (cond_pos (q := eigen hw) (fun i => (hw i).eigenvalues_nonneg) x y)

def subspace (U : Op) (T : Finset D) := U * projector T * Uᴴ

theorem subspace_valid {U : Op} (hu : Uᴴ * U = 1) (T : Finset D) (q : D → ℝ) :
    Proj (subspace U T) ∧ (subspace U T).rank ≤ T.card ∧
    ((U * spectrum q * Uᴴ) * subspace U T).trace.re = ∑ y ∈ T, q y := by
  obtain ⟨ha,hb⟩ := orthogonal T
  unfold subspace
  refine ⟨⟨by rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    ha,Matrix.mul_assoc],?_⟩,?_,?_⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul,← Matrix.mul_assoc (projector T),hb]
  · exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans
      ((rank_mul_le_left (includeBasis T) _).trans (by simpa using rank_le_card_width (includeBasis T))))
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U,hu,one_mul,← Matrix.mul_assoc (spectrum q),
      ← Matrix.mul_assoc U,trace_mul_cycle,hu,one_mul,Schumacher.mass,Complex.ofReal_re]

theorem flat {U F : Op} {T : Finset D} {q : D → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1) (hq : ∀ i ∈ T, q i ≤ a)
    (hf : Proj F) (e : subspace U T * F = F) :
    ((U * spectrum q * Uᴴ) * F).trace.re ≤ a * F.trace.re := by
  have diag : projector T = diagonal (fun i => if i ∈ T then (1:ℂ) else 0) := by
    ext i j
    simp [projector_eq, Matrix.sum_apply,single_apply,ite_and,diagonal_apply]
    split_ifs <;> grind
  let A := U * spectrum q * Uᴴ
  have low : (a • (1:Op) - A * subspace U T).PosSemidef := by
    have eq : a • (1:Op) - A * subspace U T =
        U * (a • (1:Op) - spectrum q * projector T) * Uᴴ := by
      unfold A subspace
      rw [Matrix.mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hv]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U,hu,one_mul]
    rw [eq]
    apply PosSemidef.mul_mul_conjTranspose_same
    rw [diag,Schumacher.spectrum,diagonal_mul_diagonal,← diagonal_one,← diagonal_smul,diagonal_sub]
    apply posSemidef_diagonal_iff.mpr
    intro i
    by_cases h : i ∈ T
    · simp [h,Complex.real_smul,sub_nonneg,hq i h]
    · simp [h,Complex.real_smul,ha]
  have b := (Capacity.trace_mul_posSemidef_nonneg _ _ low hf.pos).1
  rw [sub_mul,Matrix.mul_assoc,e,Matrix.smul_mul,one_mul,trace_sub,trace_smul,
    Complex.sub_re,Complex.smul_re,smul_eq_mul] at b
  exact sub_nonneg.mp b

variable [Fintype X] [DecidableEq X] {p : X → ℝ}
open Real Shannon

omit [DecidableEq X] in
theorem chi_form (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, (W i).PosSemidef) :
    chi p W = shannon 1 (average_pos hp hw).isHermitian.eigenvalues - mean p (eigen hw) := by
  simp only [chi,mean,eigen,vonNeumann_eq_shannon 1 (average_pos hp hw),
    vonNeumann_eq_shannon 1 (hw _)]

/-- Finite-block achievability with three explicit atypical probabilities. -/
theorem coding (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hw : ∀ i, (W i).PosSemidef) (ht : ∀ i, (W i).trace = 1)
    (δ : ℝ) (n k : ℕ) (hk : 0 < k) {ε : ℝ}
    (herr : loss (average_pos hp hw).isHermitian.eigenvalues δ n +
      (loss p δ n + loss (joint p (eigen hw)) δ n) +
      k * exp (-(n:ℝ)*(chi p W - 3*δ)) ≤ ε) :
    code (fun x : Word X n => tensor W x) k ε := by
  let V := average p W
  have hv := average_pos hp hw
  let r := hv.isHermitian.eigenvalues
  have tr := eigen_sum hv (average_trace hs ht)
  have he : ∀ i, ∑ y, eigen hw i y = 1 := fun i => eigen_sum (hw i) (ht i)
  have hp' : ∀ i y, 0 ≤ eigen hw i y := fun i => (hw i).eigenvalues_nonneg
  let P := sourceProjector hv δ n
  let Q := fun x : Word X n =>
    subspace (tensor (rotation hw) x) (selected p (eigen hw) δ x)
  let a := exp (-(n:ℝ)*(shannon 1 r - δ))
  let c := exp ((n:ℝ)*(mean p (eigen hw) + 2*δ))
  have eq : a*c = exp (-(n:ℝ)*(chi p W - 3*δ)) := by
    unfold a c
    rw [← exp_add,chi_form hp hw]
    congr 1
    unfold r
    ring
  let w := fun x : Word X n => prob p x
  let U := fun x : Word X n => tensor W x
  have av : average w U = copies V n := tensor_average W p n
  obtain ⟨h₁,h₂,h₃⟩ := sourceProjector_valid hv δ n
  have hP : Proj P := ⟨h₁,h₂⟩
  have ma : 1 - loss r δ n ≤ (average w U * P).trace.re := by
    rw [av,show (copies V n * P).trace = _ from h₃,Complex.ofReal_re,loss,
      sub_le_iff_le_add,Finset.sum_add_sum_compl,normalized tr]
  have qv (x : Word X n) := subspace_valid (form hw x).1 (selected p (eigen hw) δ x)
    (ConditionalTypical.cond (eigen hw) x)
  have hq : ∀ x, Proj (Q x) := fun x => (qv x).1
  have mc : 1-(loss p δ n + loss (joint p (eigen hw)) δ n) ≤
      ∑ x, w x * (U x * Q x).trace.re := by
    apply (retain hp hs hp' he δ n).trans_eq
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold w U
    rw [(form hw x).2,(qv x).2.2]
  have cost : ∀ x, ((Q x).rank:ℝ) ≤ c := fun x =>
    le_trans (Nat.cast_le.mpr (qv x).2.1) (ConditionalTypical.size hp' he p δ x)
  have cover : ∀ F, Proj F → P * F = F → (average w U * F).trace.re ≤ a * F.trace.re := by
    intro F hf e
    obtain ⟨hu,hu',ht'⟩ := source_form hv n
    rw [av,ht']
    exact flat (exp_pos _).le hu hu' (fun _ h => (spectral_interval h).2) hf e
  obtain ⟨msg,E,R,he',hr,_,es,_,err⟩ :=
    pack (fun x => prob_nonneg hp x) (normalized hs n) (tensor_pos hw) (tensor_trace ht)
      hq hP (exp_pos _).le (exp_pos _).le ma mc cost cover k
  refine complete (tensor_pos hw) hk (w := msg) (E := E) he' ?_ ?_
  · rw [show 1 - ∑ i, E i = (1 - P) + R by rw [← es]; abel]
    exact hP.compl.pos.add hr.pos
  · intro i
    refine le_trans (sub_le_sub_left ?_ _) (err i)
    rw [eq]
    exact herr

end
end FromAxioms.ChannelWords
