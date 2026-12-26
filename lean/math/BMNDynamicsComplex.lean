import math.BMNUnitaryMatch
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# The same dictionary on complex superpositions
-/
namespace Theory.PlaneWave.Dynamics
noncomputable section
set_option autoImplicit false

open Comparison Matrix Modes Filter Topology
open scoped Matrix.Norms.L2Operator
variable {M : ℕ} {g : ℝ}

abbrev Block (M : ℕ) := Matrix (Gap M) (Gap M) ℂ

def extend : Operator M →+* Block M := Complex.ofRealHom.mapMatrix

theorem extend_entry (A : Operator M) (i j : Gap M) :
    extend A i j = (A i j:ℂ) := rfl

theorem extend_star (A : Operator M) : extend (star A) = star (extend A) := by
  ext i j
  simp [star_eq_conjTranspose,extend_entry]

theorem extend_smul (A : Operator M) (x : ℝ) : extend (x • A) = x • extend A := by
  ext i j
  simp [extend_entry,Complex.real_smul]

theorem extend_continuous (M : ℕ) : Continuous (extend (M := M)) := by
  apply continuous_matrix
  intro i j
  simp only [extend_entry]
  fun_prop

theorem extend_unitary {A : Operator M} (h : A ∈ unitary (Operator M)) :
    extend A ∈ unitary (Block M) := by
  rw [Unitary.mem_iff] at h ⊢
  rw [← extend_star,← map_mul,← map_mul,h.1,h.2,map_one]
  exact ⟨rfl,rfl⟩

theorem exchange_order (J m n : ℕ) (g : ℝ) :
    Comparison.amplitude J n m g = Comparison.amplitude J m n g := by
  have e : (chain J (factor J*g))ᵀ = chain J (factor J*g) := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (chain_symmetric _ _).eq
  rw [Comparison.amplitude,dotProduct_mulVec,← mulVec_transpose,e,dotProduct_comm,Comparison.amplitude]

theorem selfadjoint (M J : ℕ) (g : ℝ) :
    star (particle M J g) = particle M J g := by
  ext i j
  simp only [star_eq_conjTranspose,conjTranspose_apply,star_trivial,particle,of_apply]
  rw [exchange_order]
  by_cases e : i = j
  · subst i
    rfl
  rw [ite_eq_right (Ne.symm e),ite_eq_right e]

def W (M J : ℕ) (g : ℝ) := extend (rotate (generator M g) (J:ℝ)⁻¹)

def string (M J : ℕ) (g : ℝ) := extend (hamiltonian M g (J:ℝ)⁻¹)

def traceOp (M J : ℕ) (g : ℝ) := extend (particle M J g)

theorem isometry (M J : ℕ) (hg : 0 ≤ g) : W M J g ∈ unitary (Block M) :=
  extend_unitary (rotation_unitary (generator_skew M hg) _)

theorem string_star (M J : ℕ) (hg : 0 ≤ g) : star (string M J g) = string M J g :=
  (extend_star _).symm.trans (congrArg extend (symmetric M hg _).eq)

theorem trace_star (M J : ℕ) (g : ℝ) : star (traceOp M J g) = traceOp M J g :=
  (extend_star _).symm.trans (congrArg extend (selfadjoint M J g))

def discrepancy (M J : ℕ) (g : ℝ) :=
  star (W M J g) * string M J g * W M J g - traceOp M J g

theorem complex_rate (M : ℕ) (hg : 0 < g) :
    Tendsto (fun J : ℕ => (J:ℝ) • (discrepancy M J g - extend (difference M g)))
      atTop (𝓝 0) := by
  have a := (aligned_iff hg (generator_skew M hg.le)).mpr rfl
  unfold Aligned at a
  have b := ((extend_continuous M).tendsto 0).comp a
  simpa only [Function.comp_def,changed,extend_smul,extend_star,map_mul,map_sub,map_zero,
    discrepancy,W,string,traceOp] using b

end
end Theory.PlaneWave.Dynamics
