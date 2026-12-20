import math.AlignedShell
import math.BosonLevels

/-!
# An exact Hilbert-space comparison for a truncated bosonic tower

The mode energies are 2 through n. Assemble the finite orthonormal
bases into one Hilbert basis. This intertwines time evolution on all
vectors and fixes the normalized vacuum and single-particle states.
The choice of bases also respects multiplication by the quadratic trace.
-/
namespace Theory.MatrixOscillator.TraceBasis
noncomputable section
set_option autoImplicit false
open DiagonalEnergy EnergyMultiplicities CyclicIsometry PairMode
open QuantumField (phase)
open scoped InnerProductSpace

abbrev TowerSpace (n : ℕ) := Space (Counts n)
def towerFlow (n : ℕ) := BosonLevels.flow (charge (n := n))

variable {n p : ℕ} [NeZero n]

def vector (a : Counts n) : MatrixSpace n := (aligned n (charge a) ⟨a,rfl⟩).val

theorem as_block (a : Shell n p) : vector a.val = (aligned n p a).val := by
  rcases a with ⟨a,rfl⟩
  rfl

theorem frequency_vector (a : Counts n) : vector a ∈ level (matrixFlow n) (charge a) :=
  (aligned n (charge a) ⟨a,rfl⟩).property

theorem orthonormal_vectors : Orthonormal ℂ (vector (n := n)) := by
  constructor
  · intro a
    exact (aligned n (charge a)).orthonormal.1 ⟨a,rfl⟩
  intro a b ne
  by_cases e : charge a = charge b
  · let i : Shell n (charge a) := ⟨a,rfl⟩
    let j : Shell n (charge a) := ⟨b,e.symm⟩
    have h : i ≠ j := fun eq => ne (congrArg Subtype.val eq)
    change ⟪vector i.val,vector j.val⟫_ℂ = 0
    rw [as_block,as_block]
    exact (aligned n _).orthonormal.2 h
  exact different (frequency_vector a) (frequency_vector b) (Nat.cast_injective.ne e)

theorem total_vectors : Total (vector (n := n)) := by
  intro x hx
  apply total_states x
  intro a
  let v : level (matrixFlow n) (charge a) := ⟨state a,state_level a⟩
  let b := aligned n (charge a)
  have e := congrArg Subtype.val (b.sum_repr v)
  change ⟪v.val,x⟫_ℂ = 0
  rw [← e,Submodule.coe_sum,sum_inner]
  apply Finset.sum_eq_zero
  intro i _
  rw [Submodule.coe_smul,inner_smul_left,← as_block,hx,mul_zero]

def traceBasis (n : ℕ) [NeZero n] : HilbertBasis (Counts n) ℂ (MatrixSpace n) :=
  .mk orthonormal_vectors (by
    apply ge_of_eq
    apply CyclicIsometry.full total_vectors (Submodule.isClosed_topologicalClosure _)
    exact fun i => Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i,rfl⟩))

def fromTower (n : ℕ) [NeZero n] : TowerSpace n ≃ₗᵢ[ℂ] MatrixSpace n :=
  (traceBasis n).repr.symm

theorem on_counts (a : Counts n) : fromTower n (BosonLevels.basis a) = vector a := by
  rw [fromTower,BosonLevels.basis,ket,HilbertBasis.repr_symm_single,traceBasis,HilbertBasis.coe_mk]

theorem on_empty (n : ℕ) [NeZero n] :
    fromTower n (BosonLevels.basis 0) = empty n := by
  let a : Shell n 0 := ⟨0,map_zero _⟩
  rw [on_counts]
  change vector a.val = _
  rw [as_block a,aligned_marked a (Or.inl rfl),special_zero]

theorem on_single (i : Mode n) :
    fromTower n (BosonLevels.basis (oneMode i)) =
      (‖Slater.single n (size i)‖:ℂ)⁻¹ • Slater.single n (size i) := by
  let a : Shell n (size i) := ⟨oneMode i,elementary i⟩
  rw [on_counts]
  change vector a.val = _
  rw [as_block a,aligned_marked a (Or.inr ⟨i,rfl⟩),special_positive (by unfold size; omega)]

theorem tower_time (t : ℝ) (x : TowerSpace n) :
    fromTower n ((towerFlow n).U t x) = (matrixFlow n).U t (fromTower n x) := by
  refine determine BosonLevels.total
    (A := (fromTower n).toLinearIsometry.comp ((towerFlow n).U t).toLinearIsometry)
    (B := ((matrixFlow n).U t).toLinearIsometry.comp (fromTower n).toLinearIsometry)
    (fun a => ?_) x
  change fromTower n ((towerFlow n).U t (BosonLevels.basis a)) =
    (matrixFlow n).U t (fromTower n (BosonLevels.basis a))
  have e := BosonLevels.on_basis (charge (n := n)) a t
  rw [towerFlow,e,map_smul,on_counts,frequency_vector a t]

end
end Theory.MatrixOscillator.TraceBasis
