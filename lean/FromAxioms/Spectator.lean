import FromAxioms.RegisterModel

/-!
# A single spare bit rules out the transpose

The first two copies of the bit used below are a two-level subspace of
the register and a separate spectator. The trace of three preparations
would have to be reversed on just one of them. An affine automorphism
of all density matrices can only reverse it on both, or on neither.
-/
namespace FromAxioms.Spectator
open Matrix ManyBitPauli ManyTables ManyBits PairWigner PairGates PairGroup
open KadisonWigner UnitaryActions StateAutomorphisms LevelFace ModelOperations QuantumCone
open scoped Kronecker ComplexOrder TensorProduct
noncomputable section

variable {n : ℕ}
local notation "P" => basisP (0 : Fin 2)
local notation "B" => densities (Fin 2)

def two (n : ℕ) : Fin 2 ↪ Bits (n+1) :=
  ⟨fun i _ => i,fun _ _ h => congrFun h 0⟩

def split (n : ℕ) : Bits (n+2) ≃ Bits (n+1) × Fin 2 :=
  (Fin.snocEquiv (fun _ : Fin (n+2) => Fin 2)).symm.trans (Equiv.prodComm _ _)

def blockPair (n : ℕ) (A C : Q) : Register (n+2) :=
  (padN (two n) A ⊗ₖ C).submatrix (split n) (split n)

theorem block_mem (n : ℕ) {A C : Q} (ha : A ∈ B) (hc : C ∈ B) :
    blockPair n A C ∈ densities (Bits (n+2)) := by
  refine ⟨((pad_mem (two n) ha).1.kronecker hc.1).submatrix _,?_⟩
  have he : (blockPair n A C).trace = (padN (two n) A ⊗ₖ C).trace :=
    (split n).sum_comp (fun k => (padN (two n) A ⊗ₖ C) k k)
  rw [he,trace_kronecker,pad_trace,ha.2,hc.2,mul_one]

theorem three (n : ℕ) (A C D X Y Z : Q) :
    (blockPair n A X * blockPair n C Y * blockPair n D Z).trace =
      (A * C * D).trace * (X * Y * Z).trace := by
  unfold blockPair
  rw [submatrix_mul_equiv,submatrix_mul_equiv,← mul_kronecker_mul,
    ← mul_kronecker_mul,pad_mul,pad_mul]
  have ht (T : Matrix (Bits (n+1) × Fin 2) (Bits (n+1) × Fin 2) ℂ) :
      (T.submatrix (split n) (split n)).trace = T.trace :=
    (split n).sum_comp (fun k => T k k)
  rw [ht,trace_kronecker,pad_trace]

theorem impossible {G : Set (Register (n+2) → Register (n+2))}
    (hg : Laws (densities (Bits (n+2))) G) {g} (hm : g ∈ G)
    (he : ∀ A ∈ B, ∀ C ∈ B, g (blockPair n A C) = blockPair n Aᵀ C) : False := by
  obtain ⟨f,hf⟩ := hg.affine _ hm
  obtain ⟨U,hu,hU⟩ := affine_wigner f (hf.image_eq.symm.trans (hg.onto g hm))
  obtain ⟨X,hx,Y,hy,hne⟩ := asymmetric
  have hp : P * P = P := by simp [basisP_eq,single_mul_single_same]
  apply hne
  rcases hU with h | h
  · have eq (A : Q) (ha : A ∈ B) : conjN U (blockPair n A P) = blockPair n Aᵀ P :=
      (h _ (block_mem n ha pole_mem)).symm.trans
        ((hf (block_mem n ha pole_mem)).symm.trans (he _ ha _ pole_mem))
    have e := triple_trace hu (blockPair n P P) (blockPair n X P) (blockPair n Y P)
    rw [eq _ pole_mem,eq _ hx,eq _ hy,three,three,hp,hp,pole_mem.2,mul_one,mul_one,
      triple_transpose] at e
    exact e.symm
  · have eq (A : Q) (ha : A ∈ B) : conjN U (blockPair n P A)ᵀ = blockPair n P A := by
      have ht : Pᵀ = P := by simp [basisP_eq]
      exact (h _ (block_mem n pole_mem ha)).symm.trans
        ((hf (block_mem n pole_mem ha)).symm.trans (by rw [he _ pole_mem _ ha,ht]))
    have e := triple_trace hu (blockPair n P P)ᵀ (blockPair n P X)ᵀ (blockPair n P Y)ᵀ
    rw [eq _ pole_mem,eq _ hx,eq _ hy,triple_transpose,three,three,hp,hp,pole_mem.2,
      one_mul,one_mul] at e
    exact e

variable {F : ℕ → StateCount.System} {T : Tables F} {b : Sites F}
  {O : Operations (F (size n)).Space} {R : Operations (F (size (n+1))).Space}

/-- Run a reversible device on its own wires, leaving the extra bit idle.
This is a statement on the original joint readings before choosing axes. -/
def Idle (T : Tables F) (n : ℕ) (O : Operations (F (size n)).Space)
    (R : Operations (F (size (n+1))).Space) : Prop :=
  ∀ g ∈ O.changes, ∃ f ∈ R.changes, ∀ z,
    (lastTable T n).table (f z) =
      TensorProduct.map g LinearMap.id ((lastTable T n).table z)

theorem exact_group (hs : ⇑(matrix T b n) '' O.states = densities (Bits (n+1)))
    (hr : ⇑(matrix T b (n+1)) '' R.states = densities (Bits (n+2)))
    (hall : AllGates (densities (Bits (n+1))) (changes O (matrix T b n)))
    (hi : Idle T n O R) : ExactGroup (changes O (matrix T b n)) := by
  have hg := laws O _ (matrix_injective T b n)
  have hk := laws R _ (matrix_injective T b (n+1))
  rw [hs] at hg
  rw [hr] at hk
  apply exact_of_no_transpose hg hall
  rintro g ⟨u,hu,he⟩ ht
  obtain ⟨v,hv,hw⟩ := hi u hu
  obtain ⟨f,hf,hh⟩ := lift_change R _ (matrix_injective T b (n+1)) hv
  apply impossible hk hf
  intro A ha C hc
  obtain ⟨x,hx,ex⟩ := hs.symm.subset (pad_mem (two n) ha)
  obtain ⟨y,ey⟩ := (b (n+1)).surjective ⟨C,hermitian_mem_span hc.1.isHermitian⟩
  obtain ⟨z,hz⟩ := (lastTable T n).onto (x ⊗ₜ[ℝ] y)
  have eq {a : (F (size n)).Space} {w} {D : Q}
      (e : matrix T b n a = padN (two n) D)
      (h : (lastTable T n).table w = a ⊗ₜ[ℝ] y) :
      matrix T b (n+1) w = blockPair n D C := by
    ext i j
    rw [split_entry T b h,e,ey]
    rfl
  rw [← eq ex hz]
  refine (hh z).trans ?_
  apply eq (a := u x)
  · rw [← he x hx,ex,ht _ (pad_mem (two n) ha),pad_transpose]
  · exact (hw z).trans (by rw [hz,TensorProduct.map_tmul,LinearMap.id_apply])

end
end FromAxioms.Spectator
