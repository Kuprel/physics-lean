import math.DropletContinuation
import math.BulkCyclicity

/-!
# Bulk readings dense in one patch determine the unitary

The labels may be countable and need only accumulate densely on one
open set. The uniqueness statement uses the linear smoothed occupation,
which is nonlocal on the plane.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MatrixOscillator CyclicDictionary CyclicIsometry Set Filter Topology
open scoped InnerProductSpace

variable (n : ℕ) [NeZero n]

theorem bulk_element (u v : MatrixSpace n) (p : Place) :
    ⟪matrixReading n p u,v⟫_ℂ = upper (fun z => ⟪u,plane n z v⟫_ℂ) p := by
  refine (matrixBulk_positive n p).inner_left_eq_inner_right u v |>.trans ?_
  exact extend_pair (plane_cont n) (plane_bound n) p.1 (Real.exp_pos _) u v

theorem continue_element (u v : MatrixSpace n) {p : Place}
    (h : ∀ᶠ q in 𝓝 p, ⟪matrixReading n q u,v⟫_ℂ = 0) :
    ∀ q, ⟪matrixReading n q u,v⟫_ℂ = 0 := by
  let f (z : ℂ) := ⟪u,plane n z v⟫_ℂ
  have c : Continuous f := continuous_const.inner ((plane_cont n).clm_apply continuous_const)
  have a (z : ℂ) : ‖f z‖ ≤ ‖u‖ * ‖v‖ :=
    (norm_inner_le_norm u (plane n z v)).trans
      (mul_le_mul_of_nonneg_left (DenseEffect.acts (plane_bound n z) v) (norm_nonneg _))
  have b (z : ℂ) : ‖(0:ℂ)‖ ≤ 0 := norm_zero.le
  have e : upper f =ᶠ[𝓝 p] upper (fun _ => (0:ℂ)) := by
    filter_upwards [h] with q hq
    rw [bulk_element] at hq
    exact hq.trans (by simp [upper, extend])
  intro q
  rw [bulk_element]
  exact (congrFun (continue_upper c continuous_const a b e) q).trans (by simp [upper, extend])

variable {I : Type*} {d : I → Place} {p : Place}

theorem patch_detects (hd : closure (range d) ∈ 𝓝 p) : Detects (matrixReading n ∘ d) := by
  intro u v h
  apply detects n
  apply continue_element n u v (p := p)
  have c : Continuous (fun q => ⟪matrixReading n q u,v⟫_ℂ) :=
    ((matrixBulk_cont n).clm_apply continuous_const).inner continuous_const
  exact mem_of_superset hd (closure_minimal (by rintro _ ⟨i,rfl⟩; exact h i)
    (isClosed_eq c continuous_const))

theorem patch_total (hd : closure (range d) ∈ 𝓝 p) :
    Total (word (matrixReading n ∘ d) (empty n)) :=
  (patch_detects n hd).total ((matrix_paired n).map (fun _ => rfl))

theorem patch_dictionary : Dictionary (matrixReading n ∘ d) (particleReading n ∘ d)
    (empty n) (filled n) (unitary n) :=
  ⟨vacuum_map n,fun i => bulk_match n (d i)⟩

theorem patch_unique (hd : closure (range d) ∈ 𝓝 p) :
    ∃! U, Dictionary (matrixReading n ∘ d) (particleReading n ∘ d) (empty n) (filled n) U :=
  ⟨unitary n,patch_dictionary n,fun _ h => unique (patch_total n hd) h (patch_dictionary n)⟩

theorem open_unique {S : Set Place} (hs : IsOpen S) (hp : p ∈ S) :
    ∃! U, Dictionary (matrixReading n ∘ ((↑) : S → Place))
      (particleReading n ∘ ((↑) : S → Place)) (empty n) (filled n) U := by
  apply patch_unique n (p := p)
  rw [Subtype.range_coe]
  exact mem_of_superset (hs.mem_nhds hp) subset_closure

end
end Theory.Droplet
