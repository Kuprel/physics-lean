import math.DropletVacancyTranslation

/-!
# Vacancy coordinates for an arbitrary superposition

The finite orbital dual has a basis indexed by the empty level.
Its wave evaluated on the plane is a polynomial of degree at
most N. The Gaussian mass of any such wave is the factorial
weighted sum of squared coefficients.
-/
namespace Theory.Droplet.Vacancy
noncomputable section
set_option autoImplicit false
open Finset

variable {N m k : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def dual (N m : ℕ) : Orbital N := fun i =>
  if i.val = m then ((-1:ℂ)^m * m.factorial)⁻¹ else 0

def coord (x : Hole N) (m : ℕ) := x (dual N m)

theorem state_coord (h : m ≤ N) (r : ℕ) :
    coord (state N m) r = if m = r then 1 else 0 := by
  have d : (m.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [coord,state_apply h,dual]
  by_cases t : m = r
  · subst r
    rw [ite_eq_left rfl,ite_eq_left rfl,mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero _ (by norm_num)) d)]
  simp [t]

theorem expand (x : Hole N) :
    x = ∑ m ∈ range (N+1), coord x m • state N m := by
  apply LinearMap.ext
  intro v
  have a : v = ∑ m ∈ range (N+1), state N m v • dual N m := by
    funext i
    rw [Finset.sum_apply,sum_eq_single_of_mem i.val (mem_range.mpr i.isLt)]
    · have d : (i.val.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      rw [state_apply (Nat.le_of_lt_succ i.isLt),Pi.smul_apply,smul_eq_mul,dual,ite_eq_left rfl]
      field_simp
    intro j _ d
    simp [dual,Ne.symm d]
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,smul_eq_mul,coord]
  conv_lhs => rw [a,map_sum]
  apply sum_congr rfl
  intro r _
  rw [map_smul,smul_eq_mul,mul_comm]

theorem wave_state (h : m ≤ N) (z : ℂ) : wave (state N m) z = z^m := by
  have a := congrFun (wave_eq N (N-m)) z
  rwa [column,Flux.Position.wave,Nat.sub_sub_self h] at a

theorem wave_expand (x : Hole N) : wave x = Cell.polynomial (coord x) N := by
  funext z
  conv_lhs => rw [expand x,wave,LinearMap.sum_apply]
  rw [Cell.polynomial]
  apply sum_congr rfl
  intro m h
  rw [LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  change coord x m * wave (state N m) z = _
  rw [wave_state (mem_range_succ_iff.mp h),mul_comm]

theorem wave_mass (x : Hole N) :
    Cell.mass (wave x) = ∑ m ∈ range (N+1), m.factorial * ‖coord x m‖^2 := by
  rw [wave_expand,(Cell.gram_integral _ _).2]

def assign (N : ℕ) (v : ℕ → H) : Hole N →ₗ[ℂ] H where
  toFun x := ∑ m ∈ range (N+1), coord x m • v (N-m)
  map_add' x y := by simp [coord,add_smul,sum_add_distrib]
  map_smul' c x := by simp [coord,Finset.smul_sum,smul_smul]

theorem assign_state (h : m ≤ N) (v : ℕ → H) :
    assign N v (state N m) = v (N-m) := by
  change ∑ r ∈ range (N+1), coord (state N m) r • v (N-r) = _
  simp [state_coord h,ite_smul,h]

theorem assign_column (h : k ≤ N) (v : ℕ → H) : assign N v (column N k) = v k := by
  rw [column,assign_state (Nat.sub_le N k),Nat.sub_sub_self h]

end
end Theory.Droplet.Vacancy
