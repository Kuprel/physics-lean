import math.BMNModesIteration

/-!
# Two rank-one terms in the projected string interaction
-/
namespace Theory.PlaneWave.Cutoff
noncomputable section
set_option autoImplicit false

open Matrix Real Modes Filter Topology
variable {M : ℕ} {g : ℝ}

def light (g : ℝ) (n : ℕ) := 1/(frequency g n * size n)

def heavy (g : ℝ) (n : ℕ) := (2*frequency g n - (frequency g n)⁻¹)/size n

theorem heavy_eq (hg : 0 ≤ g) (n : ℕ) :
    heavy g n = √2 * tail g n := by
  have a := frequency_pos hg n
  have b := size_pos n
  rw [heavy,tail]
  field_simp
  linear_combination 2 * square_frequency hg n

theorem factorization (hg : 0 ≤ g) (m n : ℕ) :
    transition g m n = light g m * light g n - heavy g m * heavy g n := by
  have a := frequency_pos hg m
  have b := frequency_pos hg n
  have c := size_pos m
  have d := size_pos n
  rw [amplitude_formula hg,light,light,heavy,heavy]
  field_simp
  ring_nf
  simp only [square_frequency hg]
  ring

theorem diagonal_shift (hg : 0 ≤ g) (n : ℕ) :
    light g n ^ 2 - heavy g n ^ 2 = Modes.shift g n := by
  rw [sq,sq,← factorization hg,transition_diag hg]
  rfl

def moment (f : ℕ → ℝ) (v : Line M) := ∑ i : Gap M, f i.val * v i

theorem two_moments (hg : 0 ≤ g) (v : Line M) (i : Gap M) :
    (scattering M g *ᵥ v) i =
      light g i.val * moment (light g) v - heavy g i.val * moment (heavy g) v := by
  simp only [mulVec,dotProduct,entry_eq,factorization hg,sub_mul,moment,
    Finset.mul_sum,Finset.sum_sub_distrib,mul_assoc]

theorem eigen_iff (hg : 0 ≤ g) (z e : ℝ) (v : Line M) :
    hamiltonian M g z *ᵥ v = e • v ↔
    ∀ i : Gap M, (bulkEnergy g i.val - e) * v i =
      z * (heavy g i.val * moment (heavy g) v - light g i.val * moment (light g) v) := by
  rw [hamiltonian,add_mulVec,smul_mulVec,funext_iff]
  simp only [Pi.add_apply,free_apply,Pi.smul_apply,smul_eq_mul,two_moments hg]
  apply forall_congr'
  intro i
  constructor <;> intro h <;> linear_combination h

end
end Theory.PlaneWave.Cutoff
