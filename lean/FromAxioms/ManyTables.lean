import FromAxioms.ManyBits
import FromAxioms.QuantumChanges

/-!
# Reading all the sites of a counted model

The chart on the linear span is obtained by iterating the model's
tomography map. Its codomain is the *span* of Hermitian matrices.
No positivity of the resulting matrix is used in building the chart.
The product formula below determines it on all simple tensors.
-/
namespace FromAxioms.ManyTables
open Matrix StateCount QuantumCone PairTables BitCoords ThreeDimensions
open ManyBitPauli KadisonWigner StateAutomorphisms
open scoped TensorProduct Kronecker ComplexOrder
noncomputable section

/-- A positive register width is written as n+1. -/
abbrev size (n : ℕ) := 2 ^ (n+1)
abbrev Sites (F : ℕ → System) := ℕ → ((F 2).Space ≃ₗ[ℝ] (quantumSystem 2).Space)
abbrev Tables (F : ℕ → System) :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → LocalTables (F a) (F b) (F (a * b))

def number : (n : ℕ) → Bits (n+1) ≃ Fin (size n)
  | 0 => { toFun := fun x => x 0, invFun := fun i _ => i
           left_inv := by intro x; funext i; fin_cases i; rfl
           right_inv := fun _ => rfl }
  | n+1 => (Fin.snocEquiv (fun _ : Fin ((n+1)+1) => Fin 2)).symm.trans
      ((Equiv.prodComm _ _).trans ((Equiv.prodCongr (number n) (Equiv.refl _)).trans finProdFinEquiv))

variable {F : ℕ → System} (T : Tables F) (b : Sites F)

def lastTable (n : ℕ) := T (size n) 2 (by unfold size; exact Nat.one_le_pow _ _ (by decide)) (by decide)

def assemble : (n : ℕ) → (F (size n)).Space ≃ₗ[ℝ] (quantumSystem (size n)).Space
  | 0 => b 0
  | n+1 =>
    let L := lastTable T n
    (LinearEquiv.ofBijective L.table ⟨System.injective L.table L.separates,L.onto⟩).trans
      ((TensorProduct.congr (assemble n) (b (n+1))).trans (kronEquiv (size n) 2))

def matrix (n : ℕ) : (F (size n)).Space →ₗ[ℝ] Register (n+1) where
  toFun x := (assemble T b n x).val.submatrix (number n) (number n)
  map_add' := by intros; simp; rfl
  map_smul' := by intros; simp; rfl

theorem matrix_hermitian {n : ℕ} (x : (F (size n)).Space) : (matrix T b n x).IsHermitian :=
  ((mem_span_iff _).mp (assemble T b n x).property).submatrix _

theorem matrix_injective (n : ℕ) : Function.Injective (matrix T b n) := by
  intro x y h
  apply (assemble T b n).injective
  apply Subtype.ext
  ext i j
  obtain ⟨a,rfl⟩ := (number n).surjective i
  obtain ⟨c,rfl⟩ := (number n).surjective j
  exact congrArg (fun X => X a c) h

theorem matrix_onto {n : ℕ} {A : Register (n+1)} (ha : A.IsHermitian) :
    ∃ x, matrix T b n x = A := by
  let B := A.submatrix (number n).symm (number n).symm
  obtain ⟨x,hx⟩ := (assemble T b n).surjective ⟨B,(mem_span_iff _).mpr (ha.submatrix _)⟩
  exact ⟨x,by simp [matrix,hx,B,submatrix_submatrix]⟩

theorem split_entry {n : ℕ} {z : (F (size (n+1))).Space}
    {x : (F (size n)).Space} {y : (F 2).Space}
    (hz : (lastTable T n).table z = x ⊗ₜ[ℝ] y) (i j : Bits ((n+1)+1)) :
    matrix T b (n+1) z i j = matrix T b n x (Fin.init i) (Fin.init j) *
      (b (n+1) y).val (i (Fin.last _)) (j (Fin.last _)) := by
  have he : assemble T b (n+1) z = kronEquiv (size n) 2 (assemble T b n x ⊗ₜ b (n+1) y) := by
    change kronEquiv _ _ (TensorProduct.congr _ _ ((lastTable T n).table z)) = _
    rw [hz, TensorProduct.congr_tmul]
  change (assemble T b (n+1) z).val _ _ = _
  rw [he]
  change kr _ _ (finProdFinEquiv _) (finProdFinEquiv _) = _
  rw [kr,submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

/-- The table of a product of local preparations, including arbitrary
weights and the order of the sites. -/
theorem product {n : ℕ} (a : Fin (n+1) → (F 2).Space) (ha : ∀ i, a i ∈ (F 2).cone) :
    ∃ x ∈ (F (size n)).cone,
      matrix T b n x = piKron (fun i => (b i.val (a i)).val) := by
  induction n with
  | zero =>
    refine ⟨a 0,ha 0,?_⟩
    ext i j
    rw [piKron_apply,Fin.prod_univ_one]
    rfl
  | succ n ih =>
    obtain ⟨x,hx,he⟩ := ih (Fin.init a) (fun i => ha i.castSucc)
    obtain ⟨z,hz,h⟩ := (lastTable T n).prepare x hx _ (ha (Fin.last _))
    refine ⟨z,hz,?_⟩
    ext i j
    rw [split_entry T b h,he,piKron_apply,piKron_apply]
    conv_rhs => rw [Fin.prod_univ_castSucc]
    rfl

theorem basis_product {m : ℕ} (u : Bits m) :
    piKron (fun i => basisP (u i)) = basisP u := by
  ext x y
  simp only [piKron_apply,basisP_eq,Matrix.single_apply]
  by_cases hx : u = x
  · subst x
    by_cases hy : u = y
    · subst y; simp
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
      simp [hy]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
    simp [hx]

def weight (n : ℕ) : (F (size n)).Space →ₗ[ℝ] ℝ where
  toFun x := (matrix T b n x).trace.re
  map_add' := by intros; simp
  map_smul' := by intros; simp [Complex.real_smul]

def preparations (n : ℕ) : Set (F (size n)).Space :=
  {x ∈ (F (size n)).cone | weight T b n x = 1}

theorem trace_one {n : ℕ} {x} (hx : x ∈ preparations T b n) :
    (matrix T b n x).trace = 1 := by
  have h := trace_real (matrix_hermitian T b x) (Matrix.PosSemidef.one.isHermitian)
  rw [Matrix.mul_one] at h
  exact h.symm.trans (by rw [show (matrix T b n x).trace.re = 1 from hx.2,Complex.ofReal_one])

theorem convex_preparations (n : ℕ) : Convex ℝ (preparations T b n) := by
  rintro x ⟨hx,ht⟩ y ⟨hy,hu⟩ r s hr hs he
  exact ⟨(F _).plus ((F _).scale hx r hr) ((F _).scale hy s hs),
    by rw [map_add,map_smul,map_smul,ht,hu,smul_eq_mul,smul_eq_mul,mul_one,mul_one,he]⟩

theorem zero_prepared (n : ℕ) (h : ∀ i, ∃ a ∈ (F 2).cone, (b i a).val = basisP (0 : Fin 2)) :
    basisP (0 : Bits (n+1)) ∈ ⇑(matrix T b n) '' preparations T b n := by
  choose a ha he using h
  obtain ⟨x,hx,hx'⟩ := product T b (fun i : Fin (n+1) => a i.val) (fun i => ha _)
  simp only [he,show (fun _ : Fin (n+1) => basisP (0 : Fin 2)) =
    (fun i => basisP ((0 : Bits (n+1)) i)) from rfl, basis_product] at hx'
  refine ⟨x,⟨hx,?_⟩,hx'⟩
  change (matrix T b n x).trace.re = 1
  rw [hx',basisP, Universal.ketbra_trace]
  simp

end
end FromAxioms.ManyTables
