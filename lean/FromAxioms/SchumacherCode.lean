import FromAxioms.TypicalSubspace
import FromAxioms.SchumacherFidelity

/-!
# A projection code with a trace-preserving failure branch

Keep the chosen subspace coherently. On failure, send one fixed
basis vector of the memory. Only the coherent branch is needed
for the fidelity lower bound.
-/
namespace FromAxioms.Schumacher
noncomputable section
open Matrix Shannon QuantumChannels QuantumCode Filter Topology
variable {D K I J : Type} [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K]
  [Fintype I] [Fintype J]

def includeBasis (T : Finset D) : Matrix D T ℂ :=
  Matrix.of fun i j => if i = j.val then 1 else 0

theorem isometry (T : Finset D) : (includeBasis T)ᴴ * includeBasis T = 1 := by
  ext i j
  simp [Matrix.mul_apply,includeBasis,Matrix.one_apply,eq_comm]

def projector (T : Finset D) := includeBasis T * (includeBasis T)ᴴ

theorem orthogonal (T : Finset D) :
    (projector T)ᴴ = projector T ∧ projector T * projector T = projector T :=
  QuantumCode.projection (isometry T)

omit [Fintype D] in
theorem projector_eq (T : Finset D) : projector T = ∑ x ∈ T, single x x 1 := by
  ext i j
  rw [← Finset.sum_coe_sort T (fun x => single x x (1:ℂ)),projector,Matrix.mul_apply,Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hi : i = x.val <;>
    simp [includeBasis,single_apply,hi,eq_comm]

def encoder (T : Finset D) (k : T) : Option ↥(Tᶜ) → Matrix T D ℂ
  | none => (includeBasis T)ᴴ
  | some x => single k x.val 1

theorem encoded (T : Finset D) (k : T) :
    ∑ i, (encoder T k i)ᴴ * encoder T k i = 1 := by
  rw [Fintype.sum_option]
  simp only [encoder,conjTranspose_conjTranspose,conjTranspose_single,star_one,
    single_mul_single_same,one_mul]
  change projector T + _ = _
  rw [projector_eq]
  rw [Finset.sum_coe_sort Tᶜ (fun x => single x x (1:ℂ)),Finset.sum_add_sum_compl]
  ext i j
  simp [Matrix.sum_apply,single_apply,ite_and,Matrix.one_apply,eq_comm]

omit [Fintype D] in
theorem hermitian (p : D → ℝ) : (spectrum p).IsHermitian :=
  isHermitian_diagonal_iff.mpr (fun x => by simp [IsSelfAdjoint])

theorem mass (p : D → ℝ) (T : Finset D) :
    (spectrum p * projector T).trace = ↑(∑ x ∈ T, p x) := by
  simp [projector_eq,Matrix.mul_sum,trace_sum,trace_mul_single,spectrum]

theorem compress (p : D → ℝ) (T : Finset D) (ht : T.Nonempty) :
    ∃ f, through (spectrum p) T f ∧ (∑ x ∈ T, p x)^2 ≤ f := by
  obtain ⟨a,ha⟩ := ht
  let E := encoder T ⟨a,ha⟩
  let R := fun _ : Unit => includeBasis T
  have hr : ∑ i, (R i)ᴴ * R i = 1 := by simp [R,isometry]
  refine ⟨_,(through_iff (hermitian _) _).mpr ⟨_,_,inferInstance,inferInstance,
    E,R,encoded _ _,hr,rfl⟩,?_⟩
  have h : cascade E R ((),none) = projector T := rfl
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun i => ‖(spectrum p * cascade E R i).trace‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ ((),none)))
  rw [h,mass,Complex.norm_real,Real.norm_eq_abs,sq_abs]


end
end FromAxioms.Schumacher

/-!
# Spectral reduction of an arbitrary memoryless density matrix
-/
namespace FromAxioms.Schumacher
noncomputable section
open Matrix Shannon QuantumChannels QuantumCode Filter Topology
variable {D K I J : Type} [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K]
  [Fintype I] [Fintype J]

def copies (ρ : Matrix D D ℂ) (n : ℕ) : Matrix (Word D n) (Word D n) ℂ :=
  Matrix.of fun w v => ∏ i, ρ (w i) (v i)

omit [DecidableEq D] in
theorem copies_mul (A B : Matrix D D ℂ) (n : ℕ) :
    copies (A * B) n = copies A n * copies B n := by
  ext w v
  simp only [copies,of_apply,Matrix.mul_apply]
  rw [Fintype.prod_sum (fun i x => A (w i) x * B x (v i))]
  simp only [Finset.prod_mul_distrib]

omit [Fintype D] [DecidableEq D] in
theorem copies_star (A : Matrix D D ℂ) (n : ℕ) :
    copies Aᴴ n = (copies A n)ᴴ := by
  ext w v
  simp [copies]

omit [Fintype D] in
theorem copies_one (n : ℕ) : copies (1 : Matrix D D ℂ) n = 1 := by
  ext w v
  simp [copies,one_apply,Finset.prod_ite_zero,funext_iff]

omit [Fintype D] in
theorem copies_diag (p : D → ℝ) (n : ℕ) :
    copies (spectrum p) n = spectrum (fun w : Word D n => prob p w) := by
  ext w v
  simp [copies,spectrum,diagonal_apply,Finset.prod_ite_zero,funext_iff,prob]

open scoped ComplexOrder
variable {ρ : Matrix D D ℂ}

theorem eigen_sum (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∑ x, hρ.isHermitian.eigenvalues x = 1 := by
  rw [hρ.isHermitian.trace_eq_sum_eigenvalues] at ht
  simpa only [Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re,Complex.one_re]
    using congrArg Complex.re ht

theorem source_form (hρ : ρ.PosSemidef) (n : ℕ) :
    let U := copies hρ.isHermitian.eigenvectorUnitary.val n
    let p := hρ.isHermitian.eigenvalues
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ copies ρ n = U * spectrum (fun w => prob p w) * Uᴴ := by
  let V := hρ.isHermitian.eigenvectorUnitary
  have hu : V.valᴴ * V.val = 1 := Unitary.coe_star_mul_self V
  have hv : V.val * V.valᴴ = 1 := Unitary.coe_mul_star_self V
  dsimp only
  refine ⟨by rw [← copies_star,← copies_mul,hu,copies_one],
    by rw [← copies_star,← copies_mul,hv,copies_one],?_⟩
  have h : ρ = V.val * spectrum hρ.isHermitian.eigenvalues * V.valᴴ :=
    hρ.isHermitian.spectral_theorem
  conv_lhs => rw [h]
  rw [copies_mul,copies_mul,copies_diag,copies_star]

theorem code_iff (hρ : ρ.PosSemidef) (n : ℕ) (f : ℝ) :
    through (copies ρ n) K f ↔ through
      (spectrum (fun w : Word D n => prob hρ.isHermitian.eigenvalues w)) K f := by
  obtain ⟨hu,hv,hs⟩ := source_form hρ n
  exact rotate_iff hu hv (by
    show (copies ρ n)ᴴ = _
    rw [← copies_star,hρ.isHermitian.eq]) (hermitian _) hs f

/-- The typical projector in the original source basis. -/
def sourceProjector (hρ : ρ.PosSemidef) (δ : ℝ) (n : ℕ) :=
  let U := copies hρ.isHermitian.eigenvectorUnitary.val n
  U * projector (typical hρ.isHermitian.eigenvalues δ n) * Uᴴ

theorem sourceProjector_valid (hρ : ρ.PosSemidef) (δ : ℝ) (n : ℕ) :
    let P := sourceProjector hρ δ n
    Pᴴ = P ∧ P * P = P ∧ (copies ρ n * P).trace =
      ↑(∑ w ∈ typical hρ.isHermitian.eigenvalues δ n, prob hρ.isHermitian.eigenvalues w) := by
  obtain ⟨hu,_,hs⟩ := source_form hρ n
  let U := copies hρ.isHermitian.eigenvectorUnitary.val n
  obtain ⟨ha,hb⟩ := orthogonal (typical hρ.isHermitian.eigenvalues δ n)
  dsimp only [sourceProjector]
  refine ⟨by rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    ha,Matrix.mul_assoc],?_,?_⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul,← Matrix.mul_assoc (projector _) (projector _),hb]
  · rw [hs]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul,trace_mul_comm U]
    simp only [Matrix.mul_assoc]
    rw [hu,Matrix.mul_one,mass]


end
end FromAxioms.Schumacher
