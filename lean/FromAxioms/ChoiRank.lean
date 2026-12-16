import FromAxioms.CodeRecovery

/-!
# Complete positivity and the minimum number of Kraus operators

The Choi matrix uses the unnormalized maximally entangled vector.
Both the equivalence and the rank statement allow non-trace-preserving
maps. The zero map has a representation with no operators.
-/

namespace FromAxioms.Choi
noncomputable section
open Matrix QuantumCode QuantumChannels Universal
open scoped ComplexOrder
universe u v
variable {n : Type u} {m : Type v} {ι : Type*} [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype ι]

abbrev Map (n m : Type*) := Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ

def matrix (Φ : Map n m) : Matrix (n × m) (n × m) ℂ :=
  Matrix.of fun i j => Φ (single i.1 j.1 1) i.2 j.2

def CP (Φ : Map n m) :=
  ∀ (r : Type u) [Fintype r] (X : Matrix (r × n) (r × n) ℂ),
    X.PosSemidef → (amplify Φ X).PosSemidef

def columns (K : ι → Matrix m n ℂ) : Matrix (n × m) ι ℂ :=
  Matrix.of fun i j => K j i.2 i.1

omit [Fintype m] [DecidableEq m] in
theorem injective : Function.Injective (matrix (n := n) (m := m)) := by
  intro Φ Ψ h
  have he (i j : n) : Φ (single i j 1) = Ψ (single i j 1) := by
    ext a b
    exact congrArg (fun M : Matrix (n × m) (n × m) ℂ => M (i,a) (j,b)) h
  apply LinearMap.ext
  intro X
  have hu (i j : n) (z : ℂ) : Φ (single i j z) = Ψ (single i j z) := by
    simpa only [← map_smul,Matrix.smul_single,smul_eq_mul,mul_one] using
      congrArg (fun A => z • A) (he i j)
  rw [matrix_eq_sum_single X]
  simp only [map_sum,hu]

omit [Fintype m] [DecidableEq m] in
theorem factor (K : ι → Matrix m n ℂ) :
    matrix (operation K) = columns K * (columns K)ᴴ := by
  ext ⟨i,a⟩ ⟨j,b⟩
  change evolve K (single i j 1) a b = _
  rw [evolve,Matrix.sum_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [Matrix.mul_apply,single_apply,columns,ite_and]

omit [DecidableEq m] in
theorem lower {Φ : Map n m} (K : ι → Matrix m n ℂ) (h : Φ = operation K) :
    (matrix Φ).rank ≤ Fintype.card ι := by
  rw [h,factor,rank_self_mul_conjTranspose]
  exact rank_le_card_width _

/-- A positive square matrix has a Gram factor with precisely rank
many columns. Drop every zero eigenvalue before multiplying by the
unitary eigenvector matrix. -/
theorem thin {A : Matrix n n ℂ} (ha : A.PosSemidef) :
    ∃ D : Matrix n (Fin A.rank) ℂ, A = D * Dᴴ := by
  let h := ha.isHermitian
  let U : Matrix n n ℂ := h.eigenvectorUnitary
  let v := h.eigenvalues
  let S : Matrix n n ℂ := diagonal fun j => (Real.sqrt (v j) : ℂ)
  let B := U * S
  have hb : B * Bᴴ = A := by
    have hs : S * Sᴴ = diagonal (RCLike.ofReal ∘ v) := by
      unfold S
      rw [diagonal_conjTranspose,diagonal_mul_diagonal]
      congr 1
      funext j
      simp only [Pi.star_apply,Complex.star_def,Complex.conj_ofReal,← sq,← Complex.ofReal_pow,
        Real.sq_sqrt (show 0 ≤ v j from ha.eigenvalues_nonneg j)]
      rfl
    unfold B
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc U S,hs]
    exact h.spectral_theorem.symm
  have hz (j : n) (hj : ¬v j ≠ 0) (i : n) : B i j = 0 := by
    simp [B,S,not_ne_iff.mp hj]
  let e : {j // v j ≠ 0} ≃ Fin A.rank := Fintype.equivFinOfCardEq h.rank_eq_card_non_zero_eigs.symm
  refine ⟨B.submatrix id (fun j => (e.symm j).val),?_⟩
  have he (a b : n) : (B * Bᴴ) a b =
      ∑ j : {j // v j ≠ 0}, B a j * star (B b j) := by
    rw [Matrix.mul_apply,← Fintype.sum_subtype_add_sum_subtype (fun j => v j ≠ 0)]
    simp only [conjTranspose_apply,add_eq_left]
    exact Finset.sum_eq_zero fun j _ => by rw [hz j j.property,zero_mul]
  refine hb.symm.trans ?_
  ext a b
  rw [he,← Equiv.sum_comp e.symm,Matrix.mul_apply]
  rfl

theorem optimal {Φ : Map n m} (h : (matrix Φ).PosSemidef) :
    ∃ K : Fin (matrix Φ).rank → Matrix m n ℂ, Φ = operation K := by
  obtain ⟨D,hd⟩ := thin h
  let K := fun j => Matrix.of fun a i => D (i,a) j
  refine ⟨K,injective ?_⟩
  rw [factor]
  exact hd

omit [Fintype m] [DecidableEq m] in
/-- A reference of input dimension suffices. -/
theorem of_idle {Φ : Map n m}
    (h : ∀ X : Matrix (n × n) (n × n) ℂ, X.PosSemidef → (amplify Φ X).PosSemidef) :
    (matrix Φ).PosSemidef := by
  let Ω : n × n → ℂ := fun i => if i.1 = i.2 then 1 else 0
  have hb (i j : n) : (ketbra Ω Ω).submatrix (Prod.mk i) (Prod.mk j) = single i j 1 := by
    ext r s
    by_cases hr : i = r <;> simp [ketbra_apply,Ω,single_apply,hr]
  have he : matrix Φ = amplify Φ (ketbra Ω Ω) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp only [matrix,amplify,of_apply,hb]
  rw [he]
  exact h _ (ketbra_posSemidef Ω)

omit [DecidableEq n] [DecidableEq m] in
theorem kraus_positive (K : ι → Matrix m n ℂ) : CP (operation K) := by
  intro r _ X hx
  classical
  rw [amplified]
  exact evolve_pos _ hx

theorem choi {Φ : Map n m} : CP Φ ↔ (matrix Φ).PosSemidef := by
  refine ⟨fun h => of_idle (h n),fun h => ?_⟩
  obtain ⟨K,hK⟩ := optimal h
  exact hK.symm ▸ kraus_positive K

theorem kraus {Φ : Map n m} : CP Φ ↔
    ∃ (d : ℕ) (K : Fin d → Matrix m n ℂ), Φ = operation K := by
  refine ⟨fun h => ⟨_,optimal (choi.mp h)⟩,?_⟩
  rintro ⟨_,K,rfl⟩
  exact kraus_positive K

/-- The attainable Kraus lengths have a least element, even in rank zero. -/
theorem minimum {Φ : Map n m} (h : CP Φ) :
    IsLeast {d : ℕ | ∃ K : Fin d → Matrix m n ℂ, Φ = operation K} (matrix Φ).rank := by
  refine ⟨optimal (choi.mp h),?_⟩
  rintro d ⟨K,he⟩
  simpa only [Fintype.card_fin] using lower K he

end
end FromAxioms.Choi
