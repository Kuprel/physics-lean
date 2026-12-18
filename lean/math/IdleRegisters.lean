import math.Spectator
import math.ProductOdds

namespace Theory.Spectator
open Matrix ManyBitPauli ManyTables ManyBits PairWigner PairGates PairGroup
open KadisonWigner UnitaryActions StateAutomorphisms LevelFace ModelOperations QuantumCone
open scoped Kronecker ComplexOrder TensorProduct
noncomputable section

variable {n : ℕ}
local notation "P" => basisP (0 : Fin 2)
local notation "B" => densities (Fin 2)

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
end Theory.Spectator
