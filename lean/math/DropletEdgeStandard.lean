import math.DropletFock
import math.DropletEdgeSignal

/-!
# A vacuum standard from the circular droplet alone

Take the two partial derivatives of a droplet moment, quantize
their complex conjugate on the real coordinate pair, and take the
norm on the vacuum. This construction requires no matrix data.
-/
namespace Theory.Droplet.Edge
noncomputable section
set_option autoImplicit false
open CompletedFock
open scoped ComplexConjugate

variable {V H : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def excitation (F : (ℝ → ℝ) → ℝ → ℂ) (q : ℕ) (X Y : Module.End ℂ V) :=
  conj (deriv (F (wave q 1 0)) 0) • X + conj (deriv (F (wave q 0 1)) 0) • Y

def amplitude (F : (ℝ → ℝ) → ℝ → ℂ) (q : ℕ)
    (j : V →ₗ[ℂ] H) (Ω : V) (X Y : Module.End ℂ V) := ‖j (excitation F q X Y Ω)‖

variable {N q : ℕ} {j : V →ₗ[ℂ] H} {Ω : V} {X Y : Module.End ℂ V}

theorem moment_excitation (hq : 0 < q) (X Y : Module.End ℂ V) :
    excitation (moment q) q X Y = raise X Y := by
  rw [excitation,(moment_derivative hq _ _ _).deriv,(moment_derivative hq _ _ _).deriv]
  simp [raise,sub_eq_add_neg]

theorem channel_dark (hq : 0 < q) {p : ℕ} (e : q ≠ p) (X Y : Module.End ℂ V) :
    excitation (moment p) q X Y = 0 := by
  rw [excitation,(moment_derivative hq _ _ _).deriv,(moment_derivative hq _ _ _).deriv]
  simp [e]

theorem Canonical.amplitude_eq (h : Canonical N q j Ω X Y) (hn : 0 < N) (hq : 0 < q) :
    amplitude (moment q) q j Ω X Y = Real.sqrt q / N := by
  rw [amplitude,moment_excitation hq,h.vacuum_scale hn hq]

theorem Canonical.monitor_eq (h : Canonical N q j Ω X Y) (hn : 0 < N)
    (hq : 0 < q) {R : ℝ} (hr : 0 < R) :
    amplitude (monitor q R) q j Ω X Y =
      Multipole.damping q R 1 * (Real.sqrt q / N) := by
  have e : excitation (monitor q R) q X Y = (Multipole.damping q R 1:ℂ) • raise X Y := by
    rw [excitation,(monitor_derivative hq _ hr _ _).deriv,(monitor_derivative hq _ hr _ _).deriv]
    simp [raise,smul_smul,sub_eq_add_neg]
  rw [amplitude,e,LinearMap.smul_apply,map_smul,norm_smul,h.vacuum_scale hn hq,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Multipole.damping_bounds q hr _).1]

def factor (N q : ℕ) := Real.sqrt (2*planck N*poisson N q)

def standard (N q : ℕ) := amplitude (moment q) q embed 1
  (coordX () (factor N q)) (coordY () (factor N q))

def calibrated (N q : ℕ) (Y : ℝ) (f : ℂ → ℝ) := signal f q Y / (standard N q:ℂ)

theorem standard_model (hn : 0 < N) (hq : 0 < q) :
    Canonical N q embed 1 (coordX () (factor N q)) (coordY () (factor N q)) := by
  apply (unique_coord hn hq () (Real.sqrt_nonneg _)).mpr
  rw [bracket hn hq,planck]
  rw [show (2:ℝ)*(1/(2*N))*(q/N) = q/(N:ℝ)^2 by field_simp,
    Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]

theorem standard_eq (hn : 0 < N) (hq : 0 < q) :
    standard N q = Real.sqrt q / N :=
  (standard_model hn hq).amplitude_eq hn hq

theorem standard_pos (hn : 0 < N) (hq : 0 < q) : 0 < standard N q := by
  rw [standard_eq hn hq]
  positivity

theorem standard_unique (h : Canonical N q j Ω X Y) (hn : 0 < N) (hq : 0 < q) :
    amplitude (moment q) q j Ω X Y = standard N q :=
  (h.amplitude_eq hn hq).trans (standard_eq hn hq).symm

end
end Theory.Droplet.Edge
