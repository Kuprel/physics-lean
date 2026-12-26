import math.HaarRibbon
import math.SpecialColour
import math.PlanarRates

/-!
# A nonzero connected example in every arity and genus

This is a family of explicit Haar Wilson graphs. Rank is the actual
matrix size. There is no cutoff, infinite volume, positive flow time
or perturbative matching here. We test the rank expansion and its
three nonvanishing clauses, leaving those other requirements of U28 open.
-/
namespace Theory.SurfaceExpansion
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.Infrared Filter SpecialColour HaarGraph PlanarRates

/-- There are k+1 faces and h handles. Values below SU(2) are unused. -/
def correlator (k h N : ℕ) : ℝ :=
  if a : 2 ≤ N then connected (colour a) (haar N) h k else 0

def coefficient (k h j : ℕ) : ℝ := if j = h then (1/2:ℝ)^k else 0

theorem exact_value {N : ℕ} (n : 3 ≤ N) (k h : ℕ) :
    correlator k h N = (1/(2*(N:ℝ)^2))^k / (N:ℝ)^(2*h) := by
  let _ : NeZero N := ⟨by omega⟩
  have a : 2 ≤ N := by omega
  rw [correlator,dite_eq_left a,all_faces,HaarGraph.coefficient (haar N) (colour a) (nonreal n),
    Fintype.card_fin]

theorem expansion (k h : ℕ) :
    evenExpansion (scale k (correlator k h)) (coefficient k h) := by
  refine PlanarRates.congr ?_ (monomial ((1/2:ℝ)^k) h)
  filter_upwards [eventually_ge_atTop 3] with N n
  simp only [scale,exact_value n,pow_mul,div_pow,mul_pow,one_pow]
  have p : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  field_simp

theorem determined {k h : ℕ} {c : Series}
    (p : evenExpansion (scale k (correlator k h)) c) : c = coefficient k h :=
  PlanarRates.unique p (expansion k h)

theorem nonzero :
    0 < coefficient 1 0 0 ∧ coefficient 0 1 1 ≠ 0 ∧ coefficient 2 0 0 ≠ 0 := by
  norm_num [coefficient]

theorem examples :
    evenExpansion (fun N => (N:ℝ)^2*correlator 1 0 N) (coefficient 1 0) ∧
    evenExpansion (correlator 0 1) (coefficient 0 1) ∧
    evenExpansion (fun N => (N:ℝ)^4*correlator 2 0 N) (coefficient 2 0) ∧
    coefficient 1 0 0 = 1/2 ∧ coefficient 0 1 1 = 1 ∧ coefficient 2 0 0 = 1/4 := by
  refine ⟨expansion 1 0,?_,expansion 2 0,?_⟩
  · refine PlanarRates.congr ?_ (expansion 0 1)
    filter_upwards with N
    simp [scale]
  norm_num [coefficient]

end
end Theory.SurfaceExpansion
