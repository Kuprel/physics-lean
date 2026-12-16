import FromAxioms.FermiSphere
import FromAxioms.FermiVariance

/-!
# Integrated three-dimensional density of states

Energies are in units of E_F, particle numbers per particle of the
reference sea. Negative cutoff energies fill no levels. The square
root at the band edge leaves the cumulative count continuously
differentiable, including at zero.
-/
namespace FromAxioms.FermiGas
noncomputable section
open MeasureTheory Real Filter Topology Set
open scoped ContDiff

def filled (z : ℝ) := z * √z
def density (z : ℝ) := 3/2 * √z
def stored (z : ℝ) := 3/5 * z * filled z

theorem cutoff_count {ℏ n : ℝ} (hh : 0 < ℏ) (hn : 0 < n) (z : ℝ) :
    count ℏ (pF ℏ n * √z) = n * filled z := by
  rw [radial_count hh hn (sqrt_nonneg z),pow_succ]
  rcases le_total 0 z with hz|hz
  · rw [Real.sq_sqrt hz,filled]
  · simp [filled,sqrt_eq_zero_of_nonpos hz]

theorem cutoff_energy {ℏ n m z : ℝ} (hh : 0 < ℏ) (hn : 0 < n) (hz : 0 ≤ z) :
    count ℏ (pF ℏ n * √z) *
      (∫ x in (0:ℝ)..1, (3*x^2) * energy m (pF ℏ n * √z * x)) =
      n * energy m (pF ℏ n) * stored z := by
  rw [cutoff_count hh hn,cold_energy,energy,energy,mul_pow,Real.sq_sqrt hz,stored]
  ring

theorem filled_deriv (z : ℝ) : HasDerivAt filled (density z) z := by
  rcases lt_trichotomy z 0 with hz|hz|hz
  · have h := (hasDerivAt_id' z).mul (Real.hasDerivAt_sqrt hz.ne)
    simpa [sqrt_eq_zero_of_nonpos hz.le,density] using! h
  · subst z
    have hs : slope filled 0 = Real.sqrt := by
      funext x
      rw [slope_def_field,filled,filled]
      by_cases hx : x = 0
      · simp [hx]
      · simp [hx]
    rw [hasDerivAt_iff_tendsto_slope,hs,density]
    simpa using! (Real.continuous_sqrt.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
  · have h := (hasDerivAt_id' z).mul (Real.hasDerivAt_sqrt hz.ne')
    have hp := Real.sqrt_pos.mpr hz
    have he : 1 * √z + z * (1 / (2 * √z)) = density z := by
      unfold density
      field_simp
      nlinarith [Real.sq_sqrt hz.le]
    rw [he] at h
    exact h

theorem stored_deriv (z : ℝ) : HasDerivAt stored (z * density z) z := by
  have h := ((hasDerivAt_id' z).const_mul (3/5)).mul (filled_deriv z)
  rw [show (3/5:ℝ)*1 * filled z + 3/5*z*density z = z * density z by
    unfold filled density; ring] at h
  exact h

theorem density_cont : Continuous density := continuous_const.mul continuous_sqrt

theorem density_bound (z : ℝ) : |density z| ≤ 2 * (1 + |z|) := by
  have he : √z ≤ 1 + |z| := Real.sqrt_le_iff.mpr ⟨by positivity,
    by nlinarith [le_abs_self z,abs_nonneg z,sq_nonneg |z|]⟩
  unfold density
  rw [abs_of_nonneg (by positivity)]
  linarith [abs_nonneg z]


end
end FromAxioms.FermiGas
