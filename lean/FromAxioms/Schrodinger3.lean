import FromAxioms.QuantumField
import FromAxioms.QEDCoulomb

/-!
# The free Schrödinger operator in three spatial dimensions

Units are ℏ = c = 1. The Laplacian sums three ordinary second derivatives
along the coordinate lines. The positive mass shell gives the slow-wave
approximation with a uniform, fourth-order error bound.
-/
namespace FromAxioms.Schrodinger3

open QuantumField Complex
open scoped RealInnerProductSpace
noncomputable section

abbrev Space := QEDCoulomb.Space

def axis (j : Fin 3) : Space := EuclideanSpace.single j 1

def laplacian (f : Space → ℂ) (x : Space) : ℂ :=
  ∑ j, second (fun s : ℝ => f (x + s • axis j)) 0

def free (m : ℝ) (f : Space → ℂ) (x : Space) := -laplacian f x / (2 * (m : ℂ))

def residual (m : ℝ) (ψ : ℝ → Space → ℂ) (t : ℝ) (x : Space) :=
  I * deriv (fun s => ψ s x) t - free m (ψ t) x

def plane (p : Space) (ω t : ℝ) (x : Space) := phase (⟪p,x⟫ - ω*t)

def quadratic (m : ℝ) (p : Space) := ‖p‖^2 / (2*m)

def energy (m : ℝ) (p : Space) := Real.sqrt (m^2 + ‖p‖^2)

def slow (m : ℝ) (p : Space) := kinetic m ‖p‖

theorem mass_shell (m : ℝ) (p : Space) :
    Wigner.interval ![energy m p,p 0,p 1,p 2] = -m^2 := by
  simp only [Wigner.interval,Matrix.cons_val_zero,Matrix.cons_val_one,
    energy,Real.sq_sqrt (by positivity : 0 ≤ m^2 + ‖p‖^2)]
  simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  ring

theorem plane_on_shell (m t : ℝ) (p x : Space) :
    shellWave ![energy m p,p 0,p 1,p 2] t (x 0) (x 1) (x 2) = plane p (energy m p) t x := by
  simp [shellWave,plane,PiLp.inner_apply,Fin.sum_univ_three,mul_comm]

theorem line_phase (p x : Space) (j : Fin 3) (s : ℝ) :
    ⟪p,x + s • axis j⟫ = ⟪p,x⟫ + s * p j := by
  simp [axis,inner_add_right,inner_smul_right,EuclideanSpace.inner_single_right]

theorem line_derivative (p x : Space) (ω t : ℝ) (j : Fin 3) (s : ℝ) :
    HasDerivAt (fun u : ℝ => ⟪p,x + u • axis j⟫ - ω*t) (p j) s := by
  simp only [line_phase]
  simpa using ((((hasDerivAt_id' s).mul_const (p j)).const_add ⟪p,x⟫).sub_const (ω*t))

theorem plane_time (p x : Space) (ω t : ℝ) :
    HasDerivAt (fun u => plane p ω u x) ((-ω : ℝ) * I * plane p ω t x) t := by
  apply phase_derivative
  simpa using (((hasDerivAt_id' t).const_mul ω).const_sub ⟪p,x⟫)

theorem plane_second (p x : Space) (ω t : ℝ) (j : Fin 3) :
    second (fun s : ℝ => plane p ω t (x + s • axis j)) 0 =
      -(p j : ℂ)^2 * plane p ω t x := by
  simpa [plane] using phase_second (line_derivative p x ω t j) 0

theorem norm_square (p : Space) : (‖p‖ : ℂ)^2 = ∑ j, (p j : ℂ)^2 := by
  exact_mod_cast EuclideanSpace.real_norm_sq_eq p

theorem plane_laplacian (p x : Space) (ω t : ℝ) :
    laplacian (plane p ω t) x = -(‖p‖ : ℂ)^2 * plane p ω t x := by
  simp only [laplacian,plane_second,← Finset.sum_mul,Finset.sum_neg_distrib,norm_square]

theorem plane_free (m : ℝ) (p x : Space) (ω t : ℝ) :
    free m (plane p ω t) x = quadratic m p * plane p ω t x := by
  rw [free,plane_laplacian,quadratic]
  push_cast
  ring

theorem plane_residual (m : ℝ) (p x : Space) (ω t : ℝ) :
    residual m (plane p ω) t x = ((ω - quadratic m p : ℝ) : ℂ) * plane p ω t x := by
  rw [residual,(plane_time p x ω t).deriv,plane_free]
  push_cast
  linear_combination (-((ω : ℂ) * plane p ω t x)) * I_mul_I

theorem dispersion (m : ℝ) (p x : Space) (ω t : ℝ) :
    I * deriv (fun s => plane p ω s x) t = free m (plane p ω t) x ↔ ω = quadratic m p := by
  rw [← sub_eq_zero]
  change residual _ _ _ _ = 0 ↔ _
  rw [plane_residual,mul_eq_zero,or_iff_left (show plane p ω t x ≠ 0 from phase_ne_zero _),
    ofReal_eq_zero,sub_eq_zero]

theorem remove_rest (m t : ℝ) (p x : Space) :
    phase (m*t) * plane p (energy m p) t x = plane p (slow m p) t x := by
  unfold plane slow kinetic energy
  rw [← phase_add]
  congr 1
  ring

theorem error (m : ℝ) (hm : 0 < m) (p : Space) :
    |slow m p - quadratic m p| ≤ ‖p‖^4 / (8*m^3) := by
  obtain ⟨hl,hu⟩ := slow_limit m ‖p‖ hm
  unfold slow kinetic quadratic
  rw [abs_of_nonpos (by linarith)]
  linarith

theorem slow_plane (m : ℝ) (hm : 0 < m) (p x : Space) (t : ℝ) :
    ‖residual m (fun s y => phase (m*s) * plane p (energy m p) s y) t x‖ ≤
      ‖p‖^4 / (8*m^3) := by
  simp only [remove_rest,plane_residual,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [show ‖plane p (slow m p) t x‖ = 1 from norm_phase _, mul_one]
  exact error m hm p

end
end FromAxioms.Schrodinger3
