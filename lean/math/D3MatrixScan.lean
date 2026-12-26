import math.D3TwoHeights

/-!
# The signal specified on traceless matrices alone

The integrand uses the trace recursion, the centered minors and
a rational radial weight. The definition contains no fermion
states, scalar equation or brane dynamics.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator MeasureTheory Droplet.Multipole
open scoped ComplexConjugate

def radialTest (N q : ℕ) (Y : ℝ) (z : ℂ) : ℂ :=
  (↑(((N:ℝ)*Y^2 / (‖z‖^2+N*Y^2))^(q+2)):ℂ) * z^q

def matrixIntegral {N k : ℕ} [NeZero N] (h : k ≤ N) (q : ℕ) (Y : ℝ) :=
  ∫ z, radialTest N q Y z *
    matrixSymbol (columnOperator N k h) (columnOperator N (k-q) (by omega)) z

def matrixScan (N k q : ℕ) (Y : ℝ) : ℂ :=
  if h : 0 < N ∧ k ≤ N then
    let : NeZero N := ⟨h.1.ne'⟩
    (conj (matrixIntegral h.2 q Y) / (Real.pi:ℂ)) /
      ((‖boundary N (k-q) (by omega)‖ * ‖boundary N k h.2‖ * ‖light N q‖ : ℝ) : ℂ)
  else 0

def matrixRatio (N k q : ℕ) (Y Z : ℝ) :=
  ‖matrixScan N k q Y‖ / ‖matrixScan N k q Z‖

theorem radialTest_eq (N q : ℕ) (Y : ℝ) :
    radialTest N q Y = window q (height N Y) := by
  funext z
  rw [radialTest,window,damping,height_sq]

variable {N k : ℕ} {Y Z : ℝ}

theorem matrix_valid_test [NeZero N] (h : k ≤ N) (q : ℕ) (hy : 0 < Y) :
    Integrable (fun z => radialTest N q Y z *
      matrixSymbol (columnOperator N k h) (columnOperator N (k-q) (by omega)) z) := by
  simp only [radialTest_eq,symbol_match]
  exact integrable_window _ _ q true (height_pos (NeZero.pos _) hy)

theorem matrix_integral_eq [NeZero N] (h : k ≤ N) (q : ℕ) (hy : 0 < Y) :
    conj (matrixIntegral h q Y) / (Real.pi:ℂ) = measured N k q h (height N Y) := by
  have u := height_pos (NeZero.pos N) hy
  rw [matrixIntegral,radialTest_eq,measured,particle_reading _ u,← giant_boundary,
    ← giant_boundary,boundary,boundary,unitary_apply,unitary_apply,
    instrument_pair (continuous_particle N) (fun z => (particle_valid N z).contraction) _ u]
  simp only [particle_read,symbol_match]

theorem matrixScan_eq (N k q : ℕ) (hy : 0 < Y) :
    matrixScan N k q Y = interior N k q Y := by
  by_cases h : 0 < N ∧ k ≤ N
  · let : NeZero N := ⟨h.1.ne'⟩
    simp only [matrixScan,interior,scan,dite_eq_left h,matrix_integral_eq h.2 q hy,
      ← giant_boundary,← quantum_light,LinearIsometryEquiv.norm_map]
  simp only [matrixScan,interior,scan,dite_eq_right h]

theorem matrixRatio_eq (N k q : ℕ) (hy : 0 < Y) (hz : 0 < Z) :
    matrixRatio N k q Y Z = contrast N k q Y Z := by
  rw [matrixRatio,matrixScan_eq _ _ _ hy,matrixScan_eq _ _ _ hz,contrast]

end
end Theory.Giant.Sea
