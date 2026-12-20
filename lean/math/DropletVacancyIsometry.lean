import math.DropletVacancyModel

/-!
# Restoring the common translation preserves every superposition

At fixed translation degree, different input levels give orthogonal
vectors or zero. Different translation degrees are orthogonal in
the Gaussian integral. Together these facts give the full norm.
-/
namespace Theory.Droplet.Vacancy
noncomputable section
set_option autoImplicit false
open Finset
open scoped InnerProductSpace

variable {N : ℕ}

theorem sum_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : ℕ → H) (s : Finset ℕ) (d : ∀ i j, i ≠ j → ⟪x i,x j⟫_ℂ = 0) :
    ‖∑ i ∈ s, x i‖^2 = ∑ i ∈ s, ‖x i‖^2 := by
  apply Complex.ofReal_injective
  have cv (y : H) : (↑(‖y‖^2):ℂ) = ⟪y,y⟫_ℂ := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) y).symm
  rw [cv,sum_inner,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i hi
  rw [inner_sum,sum_eq_single_of_mem i hi,cv]
  exact fun _ _ h => d _ _ (Ne.symm h)

theorem layer_expand (x : Hole N) (r : ℕ) :
    layer (project N) x r = ∑ m ∈ range (N+1),
      coord x m • layer (project N) (state N m) r := by
  conv_lhs => rw [expand x]
  simp only [layer,map_sum,map_smul,Finset.smul_sum]
  exact sum_congr rfl fun _ _ => smul_comm _ _ _

theorem layer_total (x : Hole N) (r : ℕ) :
    ‖layer (project N) x r‖^2 = ∑ m ∈ range (N+1),
      ‖coord x m‖^2 * ‖layer (project N) (state N m) r‖^2 := by
  rw [layer_expand,sum_sq]
  · exact sum_congr rfl fun _ _ => by rw [norm_smul,mul_pow]
  intro i j d
  rw [inner_smul_left,inner_smul_right,layer_orthogonal d]
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Isometric (P : Hole N →ₗ[ℂ] H) : Prop :=
  ∀ x, Cell.mass (restore P x) = Cell.mass (wave x)

theorem isometric (n : 0 < N) : Isometric (project N) := by
  intro x
  rw [restore,(Cell.gram_integral _ _).2,wave_mass]
  simp_rw [layer_total x,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m d
  have e := restore_single n (mem_range_succ_iff.mp d)
  rw [restore,(Cell.gram_integral _ _).2] at e
  rw [← e,Finset.sum_mul]
  apply sum_congr rfl
  intro r _
  ring

theorem Isometric.unique {P : Hole N →ₗ[ℂ] H} (h : Isometric P) (n : 0 < N)
    (k : ℕ) (d : k ≤ N) : powers P k = powers (project N) k := by
  have e : Preserves P := fun j _ => h (column N j)
  rw [(preserves_iff n P).mp e k d,projection_sq d]

end
end Theory.Droplet.Vacancy
