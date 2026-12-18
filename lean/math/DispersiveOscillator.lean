import math.SchrodingerMultiplier

/-!
# A positive higher-gradient oscillator and its exact normal coordinate
-/
namespace Theory.DispersiveWave
noncomputable section
open Real Set Filter Topology
open scoped ContDiff

/-- The scale s is an arbitrary positive real parameter. The coefficient
r of the last term vanishes in the unregulated theory. -/
abbrev Regulator := Set.Icc (0 : ℝ) 1

def unregulated : Regulator := ⟨0,le_rfl,zero_le_one⟩

def q (s p : ℝ) := s*p^2

def symbol (s : ℝ) (r : Regulator) (p : ℝ) := p^2 + s*p^4 + r.val*s^2*p^6

/-- Energy per normalized real transverse mode in Fourier variables.
The three squares are the gradient, Laplacian and gradient of the
Laplacian terms. -/
def energy (s : ℝ) (r : Regulator) (p x y : ℝ) :=
  (y^2 + (p*x)^2 + s*(p^2*x)^2 + r.val*s^2*(p^3*x)^2) / 2

def frequency (s : ℝ) (r : Regulator) (p : ℝ) :=
  p * Real.sqrt (1 + q s p + r.val * q s p ^ 2)

variable {s p : ℝ} (r : Regulator)

theorem energy_eq (s p x y : ℝ) :
    energy s r p x y = (y^2 + symbol s r p * x^2)/2 := by
  unfold energy symbol
  ring

theorem symbol_pos (hs : 0 < s) (hp : 0 < p) : 0 < symbol s r p := by
  have hr := r.property.1
  unfold symbol
  positivity

theorem positive (hs : 0 < s) (hp : 0 < p) {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    0 < energy s r p x y := by
  have hb := symbol_pos r hs hp
  rw [energy_eq]
  rcases h with hx|hy <;> positivity

theorem hamilton (s p x y : ℝ) :
    HasDerivAt (energy s r p x) y y ∧
    HasDerivAt (fun z => energy s r p z y) (symbol s r p * x) x := by
  have hx (u : ℝ) : energy s r p x u = (u^2 + symbol s r p*x^2)/2 := energy_eq ..
  rw [funext hx]
  simp_rw [energy_eq]
  constructor
  · refine ((((hasDerivAt_id' y).pow 2).add_const (symbol s r p*x^2)).div_const 2).congr_deriv ?_
    norm_num
  refine (((((hasDerivAt_id' x).pow 2).const_mul (symbol s r p)).const_add
    (y^2)).div_const 2).congr_deriv ?_
  norm_num
  ring

theorem factorization (s p : ℝ) :
    symbol s r p = p^2 * (1 + q s p + r.val * q s p ^ 2) := by
  unfold symbol q
  ring

theorem frequency_pos (hs : 0 < s) (hp : 0 < p) : 0 < frequency s r p := by
  have hr := r.property.1
  unfold frequency q
  positivity

theorem frequency_sq (hs : 0 < s) (p : ℝ) :
    frequency s r p ^ 2 = symbol s r p := by
  have hr := r.property.1
  rw [frequency,mul_pow,Real.sq_sqrt (by unfold q; positivity),factorization]

theorem unique_frequency (hs : 0 < s) (hp : 0 < p) :
    ∃! w : ℝ, 0 < w ∧ w^2 = symbol s r p := by
  refine ⟨_,⟨frequency_pos r hs hp,frequency_sq r hs _⟩,fun w h => ?_⟩
  rw [← Real.sqrt_sq h.1.le,h.2,← frequency_sq r hs,
    Real.sqrt_sq (frequency_pos r hs hp).le]

/-- Normalize a canonical complex amplitude so its energy is ω |z|². -/
def amplitude (w x y : ℝ) : ℂ :=
  ((w:ℂ) * x + Complex.I * y) / (Real.sqrt (2*w) : ℝ)

theorem normal_energy (hs : 0 < s) (hp : 0 < p) (x y : ℝ) :
    energy s r p x y = frequency s r p * ‖amplitude (frequency s r p) x y‖^2 := by
  rw [energy_eq,← frequency_sq r hs p]
  set w := frequency s r p
  have hw : 0 < w := frequency_pos r hs hp
  rw [amplitude,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (by positivity),← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp
  field_simp
  ring


def position (w x y t : ℝ) := Real.cos (t*w)*x + Real.sin (t*w)*(y/w)
def momentum (w x y t : ℝ) := Real.cos (t*w)*y - Real.sin (t*w)*(w*x)

theorem motion (hs : 0 < s) (hp : 0 < p) (x y t : ℝ) :
    let w := frequency s r p
    position w x y 0 = x ∧ momentum w x y 0 = y ∧
    HasDerivAt (position w x y) (deriv (energy s r p (position w x y t))
      (momentum w x y t)) t ∧
    HasDerivAt (momentum w x y) (-deriv (fun X => energy s r p X (momentum w x y t))
      (position w x y t)) t := by
  intro w
  obtain ⟨a,b⟩ := hamilton r s p (position w x y t) (momentum w x y t)
  rw [a.deriv,b.deriv,← frequency_sq r hs]
  refine ⟨by simp [position],by simp [momentum],?_,?_⟩
  · have hw : w ≠ 0 := (frequency_pos r hs hp).ne'
    have d := (hasDerivAt_id' t).mul_const w
    refine ((d.cos.mul_const x).add (d.sin.mul_const (y/w))).congr_deriv ?_
    unfold momentum
    field_simp
    ring
  have d := (hasDerivAt_id' t).mul_const w
  refine ((d.cos.mul_const y).sub (d.sin.mul_const (w*x))).congr_deriv ?_
  unfold position w
  have hw := (frequency_pos r hs hp).ne'
  field_simp
  ring

/-- The normalized classical coordinate has the same phase as the
one-particle evolution. -/
theorem amplitude_flow {w : ℝ} (hw : 0 < w) (x y t : ℝ) :
    amplitude w (position w x y t) (momentum w x y t) =
    SchrodingerMath.Multiplier.phase w t * amplitude w x y := by
  rw [amplitude,amplitude,SchrodingerMath.Multiplier.phase,Complex.exp_ofReal_mul_I,
    Real.cos_neg,Real.sin_neg,← mul_div_assoc]
  congr 1
  simp only [position,momentum,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_neg]
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  field_simp
  linear_combination (y:ℂ) * (Real.sin (t*w) : ℂ) * Complex.I_sq


end
end Theory.DispersiveWave
