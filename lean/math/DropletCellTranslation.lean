import math.DropletCellSeries
import math.DropletCellGram
import math.DropletEdgeStandard

/-!
# Separating a common displacement from harmonic readings

The dipole fixes the width in orbital units. Translate all points
by the same complex coordinate. For arbitrary state vectors the
Gaussian norm of the resulting polynomial implements the shift
of the generating series.
-/
namespace Theory.Droplet.Cell
noncomputable section
set_option autoImplicit false
open MeasureTheory PlaneGaussian Finset

def width (N : ℕ) := Real.sqrt N * Edge.standard N 1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {N : ℕ}

def translated (σ : ℝ) (v : ℕ → H) (q : ℕ) (z : ℂ) :=
  ∑ r ∈ range (q+1), ((q.choose r:ℂ) * ((σ:ℂ)*z)^r) • v (q-r)

def powers (v : ℕ → H) (q : ℕ) := ‖v q‖^2

theorem width_sq (hn : 0 < N) : width N ^ 2 = (N:ℝ)⁻¹ := by
  rw [width,Edge.standard_eq hn one_pos,Nat.cast_one,Real.sqrt_one,mul_pow,
    Real.sq_sqrt (by positivity)]
  field_simp

theorem points (σ : ℝ) (x : Fin N → ℂ) (q : ℕ) (z : ℂ) :
    (∑ i, (x i + σ*z)^q) =
      translated σ (fun j => ∑ i, (x i)^j) q z := by
  simp_rw [add_comm (x _),add_pow]
  rw [sum_comm,translated]
  apply sum_congr rfl
  intro r _
  rw [smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by ring

def components (σ : ℝ) (v : ℕ → H) (q r : ℕ) :=
  ((q.choose r:ℂ) * (σ:ℂ)^r) • v (q-r)

theorem components_eq (σ : ℝ) (v : ℕ → H) (q : ℕ) :
    translated σ v q = polynomial (components σ v q) q := by
  funext z
  rw [translated,polynomial]
  apply sum_congr rfl
  intro r _
  rw [components,smul_smul,mul_pow]
  congr 1
  ring

theorem translated_int (σ : ℝ) (v : ℕ → H) (q : ℕ) :
    Integrable (fun z => ‖translated σ v q z‖^2 * gaussian z) := by
  rw [components_eq]
  exact (gram_integral _ _).1

theorem translated_mass (σ : ℝ) (v : ℕ → H) (q : ℕ) :
    mass (translated σ v q) = shift (σ^2) (powers v) q := by
  rw [components_eq,(gram_integral _ _).2,shift_choose]
  apply sum_congr rfl
  intro r _
  rw [components,norm_smul,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,mul_pow,← pow_mul |σ|,Nat.mul_comm r,pow_mul,sq_abs,powers]
  ring

theorem translate (hn : 0 < N) (v : ℕ → H) :
    (fun q => mass (translated (width N) v q)) = shift (N:ℝ)⁻¹ (powers v) := by
  funext q
  rw [translated_mass,width_sq hn]

end
end Theory.Droplet.Cell
