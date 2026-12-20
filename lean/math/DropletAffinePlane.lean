import math.DropletSymplectic
import math.FluxMoments
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The dipole and quadrupole algebra before center removal

Use the phase-plane bracket of observables, with its scale fixed
by the reduced dipole form. We consider exact Dirac quantization
only for these linear and quadratic generators. The vacuum inertia
is evaluated on the filled disk, with the zero-point term retained.
-/
namespace Theory.Droplet.Affine
noncomputable section
set_option autoImplicit false
open Complex Edge
open scoped ComplexConjugate

def first (N : ℕ) (z : ℂ) : ℂ := N*z

def square (N : ℕ) (z : ℂ) : ℂ := first N z ^ 2

def rotation (N : ℕ) (z : ℂ) : ℂ := first N z * conj (first N z)

def diskEnergy (N : ℕ) := (N:ℝ)^2 * Flux.inertia (Flux.disk 0 1) / Real.pi

def slope (f : ℂ → ℂ) (v z : ℂ) := deriv (fun t : ℝ => f (z + t*v)) 0

def bracketAt (N : ℕ) (f g : ℂ → ℂ) (z : ℂ) :=
  I * (planck N:ℂ) * poisson N 1 *
    (slope f 1 z * slope g I z - slope f I z * slope g 1 z)

def bar (g : ℂ → ℂ) (z : ℂ) := conj (g z)

variable {N : ℕ}

theorem disk_value (N : ℕ) : diskEnergy N = (N:ℝ)^2 / 2 := by
  rw [diskEnergy,Flux.disk_inertia _ one_pos,norm_zero]
  have := Real.pi_ne_zero
  field_simp
  ring

theorem rotation_eq (N : ℕ) (z : ℂ) : rotation N z = ((N:ℂ)^2 * (‖z‖:ℂ)^2) := by
  rw [rotation,mul_conj,normSq_eq_norm_sq,first,norm_mul,Complex.norm_natCast]
  push_cast
  ring

theorem first_derivative (N : ℕ) (v z : ℂ) :
    HasDerivAt (fun t : ℝ => first N (z + t*v)) (N*v) 0 := by
  simpa only [first,ofReal_one,one_mul] using!
    ((((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const v).const_add z).const_mul (N:ℂ))

theorem slopes (N : ℕ) (v z : ℂ) :
    slope (first N) v z = N*v ∧
    slope (bar (first N)) v z = conj (N*v) ∧
    slope (square N) v z = 2*first N z*(N*v) ∧
    slope (bar (square N)) v z = conj (2*first N z*(N*v)) := by
  have d := first_derivative N v z
  have e : HasDerivAt (fun t : ℝ => square N (z + t*v)) (2*first N z*(N*v)) 0 := by
    simpa [square] using! d.pow 2
  exact ⟨d.deriv,d.star.deriv,e.deriv,e.star.deriv⟩

theorem dipole_bracket (hn : 0 < N) (z : ℂ) :
    bracketAt N (first N) (bar (first N)) z = 1 := by
  rw [bracketAt,(slopes N 1 z).1,(slopes N I z).1,(slopes N 1 z).2.1,
    (slopes N I z).2.1,bracket hn one_pos,planck]
  simp only [map_mul,conj_natCast,map_one,conj_I]
  push_cast
  have : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring_nf
  rw [I_sq]
  ring

theorem mixed_bracket (hn : 0 < N) (z : ℂ) :
    bracketAt N (first N) (bar (square N)) z = 2 * bar (first N) z := by
  rw [bracketAt,(slopes N 1 z).1,(slopes N I z).1,(slopes N 1 z).2.2.2,
    (slopes N I z).2.2.2,bracket hn one_pos,planck,bar]
  simp only [map_mul,conj_natCast,map_one,conj_I,map_ofNat]
  push_cast
  have : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring_nf
  rw [I_sq]
  ring

theorem shear_bracket (hn : 0 < N) (z : ℂ) :
    bracketAt N (square N) (bar (square N)) z = 4 * rotation N z := by
  rw [bracketAt,(slopes N 1 z).2.2.1,(slopes N I z).2.2.1,(slopes N 1 z).2.2.2,
    (slopes N I z).2.2.2,bracket hn one_pos,planck,rotation]
  simp only [map_mul,conj_natCast,map_one,conj_I,map_ofNat]
  push_cast
  have : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring_nf
  rw [I_sq]
  ring


structure Constants where
  translation : ℂ
  cross : ℂ
  shear : ℂ

def Represents (N : ℕ) (r : Constants) : Prop :=
  ∀ z : ℂ, bracketAt N (first N) (bar (first N)) z = r.translation ∧
    bracketAt N (first N) (bar (square N)) z = r.cross * bar (first N) z ∧
    bracketAt N (square N) (bar (square N)) z = r.shear * rotation N z

theorem coefficients (hn : 0 < N) : Represents N ⟨1,2,4⟩ :=
  fun z => ⟨dipole_bracket hn z,mixed_bracket hn z,shear_bracket hn z⟩

theorem Represents.unique {r : Constants} (h : Represents N r) (hn : 0 < N) : r = ⟨1,2,4⟩ := by
  obtain ⟨u,v,w⟩ := h 1
  rw [dipole_bracket hn] at u
  rw [mixed_bracket hn] at v
  rw [shear_bracket hn] at w
  have nz : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have b := mul_right_cancel₀ (show bar (first N) 1 ≠ 0 by simp [bar,first,nz]) v
  have c := mul_right_cancel₀ (show rotation N 1 ≠ 0 by simp [rotation,first,nz]) w
  cases r
  simp_all only

end
end Theory.Droplet.Affine
