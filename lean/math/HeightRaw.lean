import math.HeightJet

/-!
# The radial factor of a single unprojected column
-/
namespace Theory.Giant.Sea.Height
noncomputable section
set_option autoImplicit false
open MatrixOscillator CompletedFock Droplet.Multipole Filter Topology
open scoped InnerProductSpace ComplexConjugate
open MatrixOscillator.Slater Finset

variable {N k q : ℕ}

def baseline (N : ℕ) : ℂ := ∑ i : Fin N, ((i.val:ℂ)+1)

theorem total_level (h : k ≤ N) :
    ∑ i, ((levels (singleColumn N k h) i:ℂ)+1) = baseline N+k := by
  have a (i : Fin N) : (levels (singleColumn N k h) i:ℂ)+1 =
      ((i.val:ℂ)+1) + if N-k ≤ i.val then 1 else 0 := by
    rw [column_levels]
    split <;> simp
  simp_rw [a]
  rw [sum_add_distrib,baseline]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if N-k ≤ i then (1:ℂ) else 0)]
  let f := fun i : ℕ => if N-k ≤ i then (1:ℂ) else 0
  have z : ∑ i ∈ range (N-k), f i = 0 := by
    refine sum_eq_zero fun i hi => ite_eq_right (not_le.mpr (mem_range.mp hi))
  have t := sum_range_add f (N-k) k
  rw [Nat.sub_add_cancel h,z,zero_add] at t
  change ∑ i ∈ range N, f i = _
  rw [t]
  have e (x : ℕ) : f (N-k+x) = 1 := ite_eq_left (by omega)
  simp [e]

theorem no_jump (h : k ≤ N) :
    jet N 1 (liftPlane N (columnTable N k h)) =
      (baseline N+k) • liftPlane N (columnTable N k h) := by
  rw [liftPlane,LinearMap.smul_apply,map_smul,columnTable,expand_ket,state,
    weighted_det _ 0,← total_level h,Finset.sum_smul,Finset.smul_sum]
  simp only [Nat.descFactorial_zero,Nat.cast_one,mul_one,Slater.lower,Nat.sub_zero,
    Function.update_eq_self]
  exact sum_congr rfl fun _ _ => smul_comm _ _ _

theorem raw_jump (h : k ≤ N) (u : 0 < q) :
    jet N (q+1) (liftPlane N (columnTable N k h)) =
      (((N-k+q:ℕ):ℂ)+1) • liftPlane N (fall N q (columnTable N k h)) := by
  rw [liftPlane,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,fall_formula,
    columnTable,expand_ket,state,weighted_det,down_det,smul_comm (((N-k+q:ℕ):ℂ)+1)]
  congr 1
  rw [Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_smul]
  by_cases b : levels (singleColumn N k h) i = N-k+q
  · rw [b]
  rw [single_origin h u i b,smul_zero,smul_zero]

def weight (N k q r : ℕ) : ℂ :=
  if r = q then baseline N+k-q
  else -(-1:ℂ)^(q-r) * ((N:ℂ)-k+q+1)

theorem step (h : k ≤ N) (d : q ≤ k) {r : ℕ} (b : r ≤ q) :
    jet N (q-r+1) (liftPlane N ((fall N 1 ^ r) (columnTable N k h))) =
      (weight N k q r * ((N-k+1:ℕ).ascFactorial q:ℂ)) •
        liftPlane N (columnTable N (k-q) (by omega)) := by
  rw [weight]
  rcases b.eq_or_lt with eq|lt
  · subst r
    rw [ite_eq_left rfl,Nat.sub_self,zero_add,iterated_fall h d,map_smul,map_smul,no_jump,
      smul_smul,Nat.cast_sub d]
    congr 1
    ring
  rw [ite_eq_right lt.ne]
  have s := mixed_fall h d (by omega : q-r ≤ q)
  rw [show q-(q-r) = r by omega,mul_apply_eq_comp,jumpSign,ite_eq_right (by omega : q-r ≠ 0)] at s
  have t : jet N (q-r+1) (liftPlane N ((fall N 1 ^ r) (columnTable N k h))) =
      (((N-(k-r)+(q-r):ℕ):ℂ)+1) •
        liftPlane N (fall N (q-r) ((fall N 1 ^ r) (columnTable N k h))) := by
    rw [iterated_fall h (by omega : r ≤ k),map_smul,map_smul,raw_jump _ (by omega),
      map_smul,map_smul,smul_comm]
  rw [t,s,map_smul,smul_smul,show N-(k-r)+(q-r) = N-k+q by omega,Nat.cast_add,
    Nat.cast_sub h]
  congr 1
  ring

end
end Theory.Giant.Sea.Height
