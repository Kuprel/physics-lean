import math.ConicalGauss
import math.ConicalEnergy
import math.ConicalTemperature

/-!
# Four-dimensional entropy from heat and electric work

The mass is a limit of surface energies. The electric charge is the
oriented flux through a unit-coordinate sphere, which gives the same
value as every positive radius. The potential is measured relative to
infinity. No microscopic quantities occur in these definitions.
-/
namespace Theory.ThermalSphere
noncomputable section
set_option autoImplicit false
open Real Set MeasureTheory Filter Topology

def energy (L G p q : ℝ) := mass L G (parameter L p q) (momentum L p q)
def number (L G p q : ℝ) := charge L G (parameter L p q) (momentum L p q) 1
def voltage (L p q : ℝ) := -potential (momentum L p q) p

def heat (L G : ℝ) (P Q T : ℝ → ℝ) (t : ℝ) :=
  (deriv (fun s => energy L G (P s) (Q s)) t -
    voltage L (P t) (Q t) * deriv (fun s => number L G (P s) (Q s)) t) / T t

def thermal (L G p q : ℝ) :=
  ∫ t in Ioc (0:ℝ) 1, heat L G (fun s => s*p) (fun s => s*q)
    (fun s => temperature L (s*p) (s*q)) t

variable {L G p q v w t : ℝ} {P Q T : ℝ → ℝ}

theorem potential_limit (e : ℝ) : Tendsto (potential e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))

theorem energy_eq (hL : 0 < L) (G p q : ℝ) :
    energy L G p q = (p^2+q^2)/(16*G) := by
  rw [energy,mass_eq hL,sectionScale,parameter]
  field_simp
  ring

theorem number_eq (hL : 0 < L) (G p q : ℝ) :
    number L G p q = L*(p*q)/(8*G) := by
  rw [number,gauss hL one_pos,sectionScale,momentum]
  field_simp
  ring

theorem voltage_eq (hp : 0 < p) (L q : ℝ) :
    voltage L p q = q/(L*p) := by
  unfold voltage potential momentum
  field_simp

/-- The differential is independent of the direction of change of
the inner root, including a change of sign of the electric charge. -/
theorem differential (hL : 0 < L) (hG : 0 < G) (h : |Q t| < P t)
    (hP : HasDerivAt P v t) (hQ : HasDerivAt Q w t)
    (reg : Regular L (P t) (Q t) (T t)) :
    heat L G P Q T t = π*sectionScale L*v/G := by
  have hp := (abs_nonneg _).trans_lt h
  have hM := ((hP.pow 2).fun_add (hQ.pow 2)).div_const (16*G)
  have hJ := ((hP.fun_mul hQ).const_mul L).div_const (8*G)
  simp only [Pi.pow_apply] at hM
  rw [heat,div_eq_iff reg.1.ne',(regular_iff h hL).mp reg,voltage_eq hp]
  simp_rw [energy_eq hL,number_eq hL]
  rw [hM.deriv,hJ.deriv]
  unfold temperature sectionScale
  field_simp
  ring

theorem radial_heat (hL : 0 < L) (hG : 0 < G) (h : |q| < p) (ht : 0 < t) :
    heat L G (fun s => s*p) (fun s => s*q)
      (fun s => temperature L (s*p) (s*q)) t = π*sectionScale L*p/G := by
  have a : |t*q| < t*p := by
    rw [abs_mul,abs_of_pos ht]
    exact mul_lt_mul_of_pos_left h ht
  exact differential hL hG a (by simpa using (hasDerivAt_id' t).mul_const p)
    ((hasDerivAt_id' t).mul_const q) ((regular_iff a hL).mpr rfl)

theorem integrated (hL : 0 < L) (hG : 0 < G) (h : |q| < p) :
    thermal L G p q = π*sectionScale L*p/G := by
  rw [thermal,setIntegral_congr_fun measurableSet_Ioc
    (g := fun _ => π*sectionScale L*p/G) (fun _ ht => radial_heat hL hG h ht.1)]
  simp [Real.volume_real_Ioc]

theorem area_law (hL : 0 < L) (hG : 0 < G) (h : |q| < p) :
    thermal L G p q = area L (parameter L p q) (momentum L p q) p/(4*G) := by
  rw [integrated hL hG h,surface hL ((abs_nonneg _).trans_lt h)]
  ring

end
end Theory.ThermalSphere
