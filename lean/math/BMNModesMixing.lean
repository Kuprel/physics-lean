import math.BMNModesAmplitude
import math.BMNLevels

/-!
# A finite string Hamiltonian with transitions between every pair
-/
namespace Theory.PlaneWave.Modes
noncomputable section
set_option autoImplicit false

open Matrix WithLp
variable {M : ℕ}

def free (M : ℕ) (g : ℝ) : Operator M := diagonal fun n => bulkEnergy g n.val

/-- The normal ordered quartic matrix on all opposite pairs in the band. -/
def scattering (M : ℕ) (g : ℝ) : Operator M :=
  of fun m n => element M g (pair m.val) (pair n.val)

def hamiltonian (M : ℕ) (g z : ℝ) := free M g + z • scattering M g

theorem entry_eq (g : ℝ) (m n : Gap M) :
    scattering M g m n = transition g m.val n.val :=
  entry (Nat.le_of_lt_succ m.isLt) (Nat.le_of_lt_succ n.isLt) _

theorem scattering_symmetric (M : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    (scattering M g).IsHermitian := by
  ext m n
  rw [conjTranspose_apply,star_trivial,entry_eq,entry_eq,transition_symm hg]

theorem symmetric (M : ℕ) {g : ℝ} (hg : 0 ≤ g) (z : ℝ) :
    (hamiltonian M g z).IsHermitian := by
  have a : (free M g).IsHermitian := by
    ext i j
    by_cases h : i = j <;> simp [free,diagonal,h,eq_comm]
  exact a.add ((scattering_symmetric M hg).smul (star_trivial z))

theorem energy_strict {g : ℝ} (hg : 0 < g) : StrictMono (bulkEnergy g) := by
  intro i j h
  have a : (i:ℝ) < j := by exact_mod_cast h
  unfold bulkEnergy frequency
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply Real.sqrt_lt_sqrt (by positivity)
  gcongr

def basis (n : Gap M) : Line M := Pi.single n 1

def shift (g : ℝ) (n : ℕ) := -2*(g*(n:ℝ)^2)

/-- The coefficient of a different pair in the corrected eigenvector. -/
def mixing (g : ℝ) (m n : ℕ) :=
  transition g m n / (bulkEnergy g n - bulkEnergy g m)

def column (g : ℝ) (n : Gap M) : Line M := fun m => mixing g m.val n.val

@[simp] theorem mixing_diag (g : ℝ) (n : ℕ) : mixing g n n = 0 := by
  simp [mixing]

theorem free_apply (g : ℝ) (v : Line M) (i : Gap M) :
    (free M g *ᵥ v) i = bulkEnergy g i.val * v i := by rw [free,mulVec_diagonal]

theorem free_basis (g : ℝ) (n : Gap M) :
    free M g *ᵥ basis n = bulkEnergy g n.val • basis n := by
  funext i
  rw [free_apply]
  by_cases e : i = n <;> simp [basis,e]

theorem scattering_basis (g : ℝ) (m n : Gap M) :
    (scattering M g *ᵥ basis n) m = transition g m.val n.val := by
  simpa [basis,mulVec_single] using entry_eq g m n

theorem mix_equation {g : ℝ} (hg : 0 < g) (n : Gap M) :
    free M g *ᵥ column g n + scattering M g *ᵥ basis n =
      bulkEnergy g n.val • column g n + shift g n.val • basis n := by
  funext m
  rw [Pi.add_apply,free_apply,scattering_basis,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul]
  by_cases e : m = n
  · subst m
    simp [transition_diag hg.le,column,basis,shift]
  have a : bulkEnergy g n.val - bulkEnergy g m.val ≠ 0 :=
    sub_ne_zero.mpr fun h => e (Fin.ext ((energy_strict hg).injective h).symm)
  rw [basis,Pi.single_eq_of_ne e,mul_zero,add_zero]
  unfold column mixing
  field_simp
  ring

end
end Theory.PlaneWave.Modes
