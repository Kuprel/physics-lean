import math.DropletVacancyMoment
import math.DropletCellSignal

/-!
# The two-circle observable in the vacancy coordinate

In orbital units the uncentered hole has center -z and area
one. Subtracting the mean displaces both circles by -z/N.
This gives the same harmonic as the occupied determinant.
Only the portion satisfying the nesting inequality describes
a binary circle geometry. The operator uses the polynomial on
the entire plane.
-/
namespace Theory.Droplet.Vacancy
noncomputable section
set_option autoImplicit false
open MeasureTheory
open Real (pi)

def chart (N : ℕ) (z : ℂ) := (Flux.outer (Flux.cell N):ℂ) * z

def unit (N q : ℕ) : ℂ := Real.sqrt (Cell.centered N q)

def observable (N q : ℕ) := (unit N q)⁻¹ • moment N q

variable {N k q : ℕ}

theorem circles (n : 0 < N) (z : ℂ) :
    Flux.Position.geometry N (chart N z) =
      Flux.disk (offset N * z / (Real.sqrt N:ℂ)) (Flux.outer (Flux.cell N)) -
      Flux.disk ((offset N + -1) * z / (Real.sqrt N:ℂ)) (Real.sqrt (Flux.cell N)) := by
  rw [Flux.Position.geometry,Flux.hole,Flux.shift,Flux.spot,Flux.Position.position,
    Flux.Position.units_eq n,chart]
  have s := Flux.cell_pos n
  have e := Complex.ofReal_ne_zero.mpr (Flux.outer_pos s.le).ne'
  congr 2
  · rw [Complex.real_smul,Complex.real_smul,Complex.ofReal_div,offset]
    rw [show (-(N:ℂ)⁻¹) = -(Flux.cell N:ℂ) by simp [Flux.cell]]
    push_cast
    field_simp
  rw [Complex.real_smul,Complex.real_smul,offset]
  rw [show (-(N:ℂ)⁻¹) = -(Flux.cell N:ℂ) by simp [Flux.cell]]
  have d : (Flux.outer (Flux.cell N):ℂ)^2 = 1+(Flux.cell N:ℂ) := by
    exact_mod_cast Flux.outer_sq s.le
  push_cast
  linear_combination -z / (Real.sqrt N:ℂ) * d

theorem measured (n : 0 < N) (q : ℕ) (z : ℂ) :
    (∫ u : ℂ, Flux.Position.geometry N (chart N z) u • u^q) / (pi:ℂ) =
      harmonic N q * z^q / ((N:ℂ) * (Real.sqrt N:ℂ)^q) := by
  have c : Continuous (fun u : ℂ => u^q) := by fun_prop
  have s := Flux.cell_pos n
  rw [circles n z]
  simp only [Pi.sub_apply,sub_smul]
  rw [integral_sub (Flux.integrable_disk c _ _) (Flux.integrable_disk c _ _),
    Flux.disk_power _ (Flux.outer_pos s.le),Flux.disk_power _ (Real.sqrt_pos.mpr s),
    Flux.outer_sq s.le,Real.sq_sqrt s.le,Complex.real_smul,Complex.real_smul,Flux.cell,harmonic]
  push_cast
  have a := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have b : (N:ℂ) ≠ 0 := by exact_mod_cast n.ne'
  rw [div_pow,div_pow,mul_pow,mul_pow]
  field_simp

theorem symbol (n : 0 < N) (q : ℕ) (z : ℂ) :
    Cell.momentSymbol N q (chart N z) = harmonic N q / unit N q * z^q := by
  have r : Real.sqrt ((N:ℝ)^q) = Real.sqrt N ^ q := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt N ^ q),← pow_mul,Nat.mul_comm q,
      pow_mul,Real.sq_sqrt (by positivity)]
  rw [Cell.momentSymbol,measured n,Cell.standard,Real.sqrt_div' _ (by positivity),r,unit]
  push_cast
  have a : (N:ℂ) ≠ 0 := by exact_mod_cast n.ne'
  have b : (Real.sqrt N:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp

theorem observable_column (h : k ≤ N) (d : q ≤ k) :
    observable N q (column N k) = (harmonic N q / unit N q) • column N (k-q) := by
  rw [observable,LinearMap.smul_apply,column,moment_state,smul_smul,column,
    show N-(k-q) = N-k+q by omega,div_eq_inv_mul]

theorem multiplication (n : 0 < N) (h : k ≤ N) (d : q ≤ k) (z : ℂ) :
    wave (observable N q (column N k)) z =
      Cell.momentSymbol N q (chart N z) * wave (column N k) z := by
  rw [observable_column h d,symbol n]
  change (harmonic N q / unit N q) * wave (column N (k-q)) z = _
  rw [wave_eq,wave_eq,Flux.Position.wave,Flux.Position.wave,
    show N-(k-q) = N-k+q by omega,pow_add]
  ring

end
end Theory.Droplet.Vacancy
