import math.BMNSphereActions
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Finite packets of a rotating transverse boson
-/
namespace Theory.PlaneWave.Modes
noncomputable section
set_option autoImplicit false

open Real Sphere
open scoped RealInnerProductSpace

abbrev Band := Finset ℤ

/-- An arbitrary real amplitude and initial phase at each signed mode. -/
structure Packet where
  amplitude : ℤ → ℝ
  initial : ℤ → ℝ

def omega (g : ℝ) (k : ℤ) := √(1+g*(k:ℝ)^2)

theorem omega_pos {g : ℝ} (hg : 0 ≤ g) (k : ℤ) : 0 < omega g k := by
  unfold omega
  positivity

theorem omega_sq {g : ℝ} (hg : 0 ≤ g) (k : ℤ) :
    omega g k ^ 2 = 1+g*(k:ℝ)^2 := sq_sqrt (by positivity)

@[simp] theorem omega_flip (g : ℝ) (k : ℤ) : omega g (-k) = omega g k := by
  simp [omega]

@[simp] theorem omega_nat (g : ℝ) (n : ℕ) : omega g n = frequency g n := by
  simp [omega,frequency]

def angleAt (p : Packet) (g t σ : ℝ) (i : ℤ) :=
  (i:ℝ)*σ + (omega g i*t + p.initial i)

def amplitude (p : Packet) (g : ℝ) (i : ℤ) := p.amplitude i / √(omega g i)

def position (S : Band) (p : Packet) (g t σ : ℝ) :=
  ∑ i ∈ S, amplitude p g i • radial (angleAt p g t σ i)

def speed (S : Band) (p : Packet) (g t σ : ℝ) :=
  ∑ i ∈ S, (amplitude p g i * omega g i) • along (angleAt p g t σ i)

def change (S : Band) (p : Packet) (g t σ : ℝ) :=
  ∑ i ∈ S, (amplitude p g i * i) • along (angleAt p g t σ i)

theorem derivative_time (S : Band) (p : Packet) (g t σ : ℝ) :
    HasDerivAt (fun s => position S p g s σ) (speed S p g t σ) t := by
  unfold position speed
  apply HasDerivAt.fun_sum
  intro i _
  have a : HasDerivAt (fun s => angleAt p g s σ i) (omega g i) t := by
    simpa only [mul_one] using! ((((hasDerivAt_id' t).const_mul (omega g i)).add_const
      (p.initial i)).const_add (i*σ))
  rw [mul_smul]
  exact (radial_deriv a).const_smul (amplitude p g i)

theorem derivative_space (S : Band) (p : Packet) (g t σ : ℝ) :
    HasDerivAt (position S p g t) (change S p g t σ) σ := by
  unfold position change
  apply HasDerivAt.fun_sum
  intro i _
  have a : HasDerivAt (fun s => angleAt p g t s i) (i:ℝ) σ := by
    simpa only [mul_one] using! (((hasDerivAt_id' σ).const_mul (i:ℝ)).add_const
      (omega g i*t+p.initial i))
  rw [mul_smul]
  exact (radial_deriv a).const_smul (amplitude p g i)

def alongString (S : Band) (p : Packet) (g t σ : ℝ) :=
  data (position S p g t σ) (speed S p g t σ) (change S p g t σ)

end
end Theory.PlaneWave.Modes
