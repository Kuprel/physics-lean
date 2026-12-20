import math.OccupationCyclicity
import math.QuantumDroplet

/-!
# The vacuum is cyclic for the bulk field alone

No time translations or independent trace insertions are needed.
Restricting to an arbitrary dense set of bulk positions also works.
Consequently the vacuum and the bulk operators determine the
intertwining unitary uniquely.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MatrixOscillator CyclicDictionary CyclicIsometry Filter Topology Real
open scoped InnerProductSpace
variable (n : ℕ) [NeZero n]

def matrixReading (p : Place) (x : MatrixSpace n) := matrixBulk n p x
def particleReading (n : ℕ) (p : Place) (x : ParticleSpace n) := particleBulk n p x

theorem matrix_paired : Paired (matrixReading n) id :=
  fun p => (matrixBulk_positive n p).inner_left_eq_inner_right

theorem particle_paired (n : ℕ) : Paired (particleReading n) id :=
  fun p => (particleBulk_positive n p).inner_left_eq_inner_right

theorem detects : Detects (matrixReading n) := by
  intro u v h z
  let x := (√(n:ℝ))⁻¹ • z
  have e : plane n x = matrixOccupation n z := by
    unfold plane x
    rw [smul_inv_smul₀ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos n)))]
  rw [← e]
  have a : Tendsto (fun y => ⟪extend (plane n) x y u,v⟫_ℂ) (𝓝[>] (0:ℝ))
      (𝓝 ⟪plane n x u,v⟫_ℂ) :=
    ((show Continuous (fun T : MatrixSpace n →L[ℂ] MatrixSpace n => ⟪T u,v⟫_ℂ) from
      (continuous_id.clm_apply continuous_const).inner continuous_const).tendsto _).comp
        (boundary (f := plane n) (plane_cont n) (plane_bound n) x)
  apply tendsto_nhds_unique a
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have q := (h (x,log y)).symm
  simpa only [matrixReading, matrixBulk, upper, Real.exp_log (show 0 < y from hy)] using q

theorem bulk_total : Total (word (matrixReading n) (empty n)) :=
  (detects n).total (matrix_paired n)

theorem bulk_dictionary :
    Dictionary (matrixReading n) (particleReading n) (empty n) (filled n) (unitary n) :=
  ⟨vacuum_map n,bulk_match n⟩

theorem fermion_total : Total (word (particleReading n) (filled n)) := by
  intro y h
  obtain ⟨x,rfl⟩ := (unitary n).surjective y
  have e : x = 0 := by
    apply bulk_total n
    intro w
    rw [← (unitary n).inner_map_map, (bulk_dictionary n).words, h]
  rw [e, map_zero]

theorem bulk_unique :
    ∃! U, Dictionary (matrixReading n) (particleReading n) (empty n) (filled n) U :=
  ⟨unitary n,bulk_dictionary n,fun _ h => unique (bulk_total n) h (bulk_dictionary n)⟩

theorem dense_unique {I : Type*} {d : I → Place} (hd : DenseRange d) :
    ∃! U, Dictionary (matrixReading n ∘ d) (particleReading n ∘ d) (empty n) (filled n) U := by
  have h := dense_total (matrix_paired n) (bulk_total n) hd
    (fun x y => ((matrixBulk_cont n).clm_apply continuous_const).inner continuous_const)
  have m : Dictionary (matrixReading n ∘ d) (particleReading n ∘ d) (empty n) (filled n)
      (unitary n) := ⟨vacuum_map n,fun i => bulk_match n (d i)⟩
  exact ⟨unitary n,m,fun _ g => unique h g m⟩

end
end Theory.Droplet
