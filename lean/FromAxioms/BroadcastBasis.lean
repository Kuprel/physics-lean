import FromAxioms.Broadcast

/-!
# A common basis for commuting quantum states

Use the orthogonal decomposition into joint eigenspaces, retaining
only nonzero spaces so the indexing family is finite.
-/

namespace FromAxioms.Broadcast
noncomputable section
open Matrix Choi QuantumChannels QuantumCode Composite
open scoped ComplexOrder Kronecker
universe u v
variable {n : Type u} [Fintype n] [DecidableEq n] {A B T L : Matrix n n ℂ}
variable {ι : Type v} [Fintype ι]

theorem simultaneous (F : ι → Matrix n n ℂ)
    (hs : ∀ i, (F i).IsHermitian) (hc : ∀ i j, Commute (F i) (F j)) :
    ∃ U : Matrix n (Fin (Fintype.card n)) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ i, ∃ d : Fin (Fintype.card n) → ℂ, F i = U * diagonal d * Uᴴ := by
  classical
  let T : ι → Module.End ℂ (EuclideanSpace ℂ n) := fun i => (F i).toEuclideanLin
  have ht : ∀ i, (T i).IsSymmetric := fun i =>
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (hs i)
  have hcomm : Pairwise (Function.onFun Commute T) := by
    intro i j _
    apply LinearMap.ext
    intro z
    apply WithLp.ofLp_injective 2
    simp only [Module.End.mul_apply,T,toEuclideanLin,toLpLin_apply,WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec,(hc i j).eq]
  let V := fun a : ι → ℂ => ⨅ i, Module.End.eigenspace (T i) (a i)
  let J := {a : ι → ℂ // V a ≠ ⊥}
  have he (a : J) (i : ι) : (T i).HasEigenvalue (a.val i) := by
    apply Module.End.hasEigenvalue_iff.mpr
    intro h
    exact a.property (eq_bot_iff.mpr ((iInf_le _ i).trans_eq h))
  let e : J → (∀ i, (T i).Eigenvalues) := fun a i => ⟨a.val i,he a i⟩
  have : Finite J := Finite.of_injective e (fun a b h =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i)))
  let := Fintype.ofFinite J
  have ho := (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces ht).comp
    (show Function.Injective (fun a : J => a.val) from Subtype.val_injective)
  have hd : DirectSum.IsInternal (fun a : J => V a.val) := by
    apply ho.isInternal_iff.mpr
    apply Submodule.orthogonal_eq_bot_iff.mpr
    exact (iSup_ne_bot_subtype V).trans
      (LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute ht hcomm)
  have hn : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := by simp
  let b := hd.subordinateOrthonormalBasis hn ho
  let a := EuclideanSpace.basisFun n ℂ
  let U := a.toBasis.toMatrix b
  have hu : U * Uᴴ = 1 := a.toMatrix_orthonormalBasis_self_mul_conjTranspose b
  refine ⟨U,a.toMatrix_orthonormalBasis_conjTranspose_mul_self b,hu,?_⟩
  intro i
  let d := fun j => (hd.subordinateOrthonormalBasisIndex hn j ho).val i
  have hb (j) : T i (b j) = d j • b j := by
    apply Module.End.mem_eigenspace_iff.mp
    exact (Submodule.mem_iInf _).mp (hd.subordinateOrthonormalBasis_subordinate hn j ho) i
  have hu' (r j) : U r j = (b j).ofLp r := by
    rw [show U = a.toBasis.toMatrix b from rfl,Module.Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply]
    exact EuclideanSpace.basisFun_repr _ _ _ _
  have hv : F i * U = U * diagonal d := by
    ext r j
    rw [mul_diagonal,Matrix.mul_apply]
    simp only [hu']
    simpa only [T,toEuclideanLin,toLpLin_apply,WithLp.ofLp_toLp,WithLp.ofLp_smul,Pi.smul_apply,
      smul_eq_mul,mulVec,dotProduct,mul_comm (d j)] using
      congrArg (fun x => x.ofLp r) (hb j)
  exact ⟨d,by rw [← hv,Matrix.mul_assoc,hu,Matrix.mul_one]⟩


end
end FromAxioms.Broadcast

/-! ## Broadcasting by an isometry in a common basis -/

namespace FromAxioms.Broadcast
noncomputable section
open Matrix Choi QuantumChannels QuantumCode Composite
open scoped ComplexOrder Kronecker
universe u v
variable {n : Type u} [Fintype n] [DecidableEq n] {A B T L : Matrix n n ℂ}
variable {ι : Type v} [Fintype ι] {r : Type*} [Fintype r] [DecidableEq r]

def duplicate (U : Matrix n r ℂ) : Matrix (n × n) r ℂ :=
  Matrix.of fun i k => U i.1 k * U i.2 k

omit [DecidableEq n] [Fintype r] in
theorem iso (U : Matrix n r ℂ) (hu : Uᴴ * U = 1) :
    (duplicate U)ᴴ * duplicate U = 1 := by
  ext i j
  have he : ((duplicate U)ᴴ * duplicate U) i j = (Uᴴ * U) i j * (Uᴴ * U) i j := by
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,duplicate,of_apply,
      conjTranspose_apply,star_mul,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [he,hu]
  by_cases h : i = j <;> simp [one_apply,h]

omit [DecidableEq n] in
theorem reduce (U : Matrix n r ℂ) (hu : Uᴴ * U = 1) (d : r → ℂ) :
    let M := duplicate U * diagonal d * (duplicate U)ᴴ
    ptraceA M = U * diagonal d * Uᴴ ∧ ptraceB M = U * diagonal d * Uᴴ := by
  have ht (k : r) : ∑ j, star (U j k) * U j k = 1 := by
    simpa [Matrix.mul_apply] using congrArg (fun M => M k k) hu
  constructor <;> ext i j <;>
    simp only [ptraceA_apply,ptraceB_apply,Matrix.mul_apply,diagonal_apply,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
      duplicate,of_apply,conjTranspose_apply,star_mul] <;> rw [Finset.sum_comm] <;>
    refine Finset.sum_congr rfl fun k _ => ?_
  all_goals
    calc
      _ = (∑ l, star (U l k) * U l k) * (U i k * d k * star (U j k)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
      _ = _ := by rw [ht,one_mul]

def writer (U : Matrix n r ℂ) := operation fun _ : Unit => duplicate U * Uᴴ

theorem writer_channel (U : Matrix n r ℂ) (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1) :
    IsChannel (writer U) := by
  apply QuantumCode.channel
  rw [Finset.univ_unique,Finset.sum_singleton,conjTranspose_mul,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,Matrix.mul_assoc U,iso U hu,Matrix.mul_one,hv]

omit [DecidableEq n] in
theorem writer_copies (U : Matrix n r ℂ) (hu : Uᴴ * U = 1) (d : r → ℂ) :
    Copies (writer U) (U * diagonal d * Uᴴ) := by
  have he : writer U (U * diagonal d * Uᴴ) = duplicate U * diagonal d * (duplicate U)ᴴ := by
    change evolve (fun _ : Unit => duplicate U * Uᴴ) (U * diagonal d * Uᴴ) = _
    rw [evolve,Finset.univ_unique,Finset.sum_singleton,conjTranspose_mul,
      conjTranspose_conjTranspose,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,Matrix.mul_assoc (duplicate U) Uᴴ U,hu,Matrix.mul_one,
      Matrix.mul_assoc _ Uᴴ U,hu,Matrix.mul_one]
  unfold Copies
  rw [he]
  exact (reduce U hu d).symm

/-- One deterministic quantum channel has both marginals equal to each input. -/
def Broadcastable (F : ι → Matrix n n ℂ) :=
  ∃ Φ : Choi.Map n (n × n), IsChannel Φ ∧ ∀ i, Copies Φ (F i)

/-- Exact broadcasting is possible exactly for commuting families.
The result also applies to unnormalized positive inputs. -/
theorem no_broadcasting (F : ι → Matrix n n ℂ) (hp : ∀ i, (F i).PosSemidef) :
    Broadcastable F ↔ ∀ i j, Commute (F i) (F j) := by
  constructor
  · rintro ⟨Φ,hc,h⟩ i j
    exact commute hc (hp i) (hp j) (h i) (h j)
  · intro h
    obtain ⟨U,hu,hv,hd⟩ := simultaneous F (fun i => (hp i).isHermitian) h
    refine ⟨writer U,writer_channel U hu hv,fun i => ?_⟩
    obtain ⟨d,he⟩ := hd i
    rw [he]
    exact writer_copies U hu d


end
end FromAxioms.Broadcast
