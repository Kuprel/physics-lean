import FromAxioms.Measurement
import FromAxioms.Stinespring

/-!
# A common pointer for all outcomes

The pointer is the last coordinate. For an instrument the output is a
classical record paired with the unnormalized conditional state. Retaining
the individual blocks ensures that the dilation realizes every branch.
-/
namespace FromAxioms.PointerDilation
noncomputable section
open Matrix Measurement Composite QuantumChannels
open scoped MatrixOrder ComplexOrder Kronecker

variable {N M I : Type*} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
  [Fintype I] [DecidableEq I]

def slot (N : Type*) [DecidableEq N] (i : I) : Matrix (N × I) (N × I) ℂ :=
  diagonal fun x => if x.2 = i then 1 else 0

theorem pointer (N I : Type*) [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I] :
    Projective (slot N (I := I)) := by
  constructor
  · intro i
    rw [IsHermitian,slot,diagonal_conjTranspose]
    congr 1
    funext x
    simp
  · intro i
    rw [slot, diagonal_mul_diagonal]
    congr 1
    funext x
    split <;> simp
  · intro i j hij
    rw [slot, slot, diagonal_mul_diagonal]
    have h : (fun x : N × I => (if x.2 = i then (1:ℂ) else 0) *
        (if x.2 = j then 1 else 0)) = 0 := by
      funext x
      by_cases hx : x.2 = i
      · simp [hx,hij]
      · simp [hx]
    rw [h]
    exact diagonal_zero
  · ext x y
    by_cases h : x = y <;> simp [Matrix.sum_apply,slot,Matrix.one_apply,h]

theorem compress (K : I → Matrix N N ℂ) (i : I) :
    (writer K)ᴴ * slot N i * writer K = (K i)ᴴ * K i := by
  ext a b
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  simp [slot, Matrix.mul_diagonal,writer,mul_ite,ite_mul]

/-- Naimark's theorem for an arbitrary finite family of effects. -/
theorem naimark (E : I → Matrix N N ℂ) (pos : ∀ i, (E i).PosSemidef) (total : ∑ i, E i = 1) :
    ∃ (V : Matrix (N × I) N ℂ) (P : I → Matrix (N × I) (N × I) ℂ),
      Vᴴ * V = 1 ∧ Projective P ∧ ∀ i, E i = Vᴴ * P i * V := by
  let K := fun i => CFC.sqrt (E i)
  have eq (i : I) : (K i)ᴴ * K i = E i := by
    have he : (K i)ᴴ = K i := (CFC.sqrt_nonneg (E i)).posSemidef.isHermitian
    rw [he]
    exact CFC.sqrt_mul_sqrt_self _ (pos i).nonneg
  exact ⟨writer K, slot N, writer_isometry K (by simp only [eq,total]), pointer N I,
    fun i => by rw [compress,eq]⟩

/-- The instrument with its outcome stored in an orthogonal register. -/
def flagged (Φ : I → Choi.Map N M) : Choi.Map N (M × I) where
  toFun ρ := Matrix.of fun x y => if x.2 = y.2 then Φ x.2 ρ x.1 y.1 else 0
  map_add' X Y := by
    ext a b
    by_cases h : a.2 = b.2 <;> simp [h]
  map_smul' c X := by
    ext a b
    by_cases h : a.2 = b.2 <;> simp [h]

omit [DecidableEq N] in
theorem flag_channel (Φ : I → Choi.Map N M) (cp : ∀ i, Choi.CP (Φ i))
    (tp : ∀ ρ, ∑ i, (Φ i ρ).trace = ρ.trace) : IsChannel (flagged Φ) := by
  constructor
  · intro R _ X hx
    classical
    let f : R × (M × I) → R × M := fun x => (x.1,x.2.1)
    let P := fun i => diagonal fun x : R × (M × I) => if x.2.2 = i then (1:ℂ) else 0
    have e : amplify (flagged Φ) X = ∑ i, P i * (amplify (Φ i) X).submatrix f f * (P i)ᴴ := by
      ext ⟨a,b,i⟩ ⟨c,d,j⟩
      simp [amplify,flagged,Matrix.sum_apply,P,diagonal_mul,mul_diagonal,
        diagonal_conjTranspose,f,ite_mul,mul_ite,eq_comm]
      split <;> simp_all
    rw [e]
    exact Matrix.posSemidef_sum _ fun i _ =>
      ((cp i R X hx).submatrix f).mul_mul_conjTranspose_same _
  · intro ρ
    simpa [flagged,trace,Fintype.sum_prod_type_right] using tp ρ

/-- A single unitary with pure auxiliary input followed by a pointer
readout gives every unnormalized output, including zero-probability ones. -/
theorem instrument (Φ : I → Choi.Map N M) (cp : ∀ i, Choi.CP (Φ i))
    (tp : ∀ ρ, ∑ i, (Φ i ρ).trace = ρ.trace) (q : M × I) :
    ∃ U : Matrix ((N × (M × I)) × (M × I)) ((N × (M × I)) × (M × I)) ℂ,
      U ∈ unitaryGroup _ ℂ ∧ Projective (slot M (I := I)) ∧
      ∀ ρ i, Φ i ρ = (ptraceA (U * ((ρ ⊗ₖ single q q (1:ℂ)) ⊗ₖ single q q (1:ℂ)) * Uᴴ)).submatrix
        (fun a => (a,i)) (fun a => (a,i)) := by
  obtain ⟨U,hu,e⟩ := Stinespring.unitary_realization (flag_channel Φ cp tp) q
  refine ⟨U,hu,pointer M I,fun ρ i => ?_⟩
  rw [← e]
  ext a b
  simp [flagged]

end
end FromAxioms.PointerDilation
