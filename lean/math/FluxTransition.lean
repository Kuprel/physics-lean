import math.FluxGram

/-!
# Normalized readings between charge eigenstates

For any observable the power is insensitive to wavefunction scales
and phases. The potential scale itself cancels from the canonical
amplitude. Neither statement imposes a radial law for the observable.
-/
namespace Theory.Droplet.Flux.Position
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate

def amplitude (N : ℕ) (K : ℝ → ℝ) (g f A : ℂ → ℂ) :=
  test N K g f A / (Real.sqrt (‖gram N K g g‖ * ‖gram N K f f‖) : ℂ)

def transition (N k q : ℕ) (A : ℂ → ℂ) :=
  amplitude N (potential N) (wave N (k-q)) (wave N k) A

variable {N k l q : ℕ} {K : ℝ → ℝ} {f g : ℂ → ℂ}

theorem amplitude_power (N : ℕ) (K : ℝ → ℝ) (g f A : ℂ → ℂ) :
    ‖amplitude N K g f A‖^2 =
      ‖test N K g f A‖^2 / (‖gram N K g g‖ * ‖gram N K f f‖) := by
  rw [amplitude,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (by positivity)]

theorem amplitude_scale {v w : ℂ → ℂ} {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0)
    (p : Set.EqOn g (fun z => c * v z) (domain N))
    (s : Set.EqOn f (fun z => d * w z) (domain N)) (K : ℝ → ℝ) (A : ℂ → ℂ) :
    ‖amplitude N K g f A‖^2 = ‖amplitude N K v w A‖^2 := by
  rw [amplitude_power,amplitude_power,test_scale p s,gram_scale p p,gram_scale s s]
  simp only [norm_mul,Complex.norm_conj]
  rw [show ∀ b a : ℝ, ‖c‖ * ‖c‖ * b * (‖d‖ * ‖d‖ * a) = (‖c‖*‖d‖)^2 * (b*a) from fun _ _ => by ring,
    mul_pow,mul_div_mul_left _ _ (by positivity)]

theorem Regular.scale (h : Regular N K) (hn : 0 < N) (g f : ℂ → ℂ) :
    gram N K g f = (Real.exp (-K 0):ℂ) * gram N (potential N) g f := by
  rw [gram,gram,← integral_const_mul]
  apply setIntegral_congr_fun (show MeasurableSet (domain N) from measurableSet_ball)
  intro z hz
  dsimp only
  rw [h.weight hn hz,metric_eq hn,Complex.ofReal_mul]
  ring

theorem Regular.amplitude_eq (h : Regular N K) (hn : 0 < N) (g f A : ℂ → ℂ) :
    amplitude N K g f A = amplitude N (potential N) g f A := by
  rw [amplitude,amplitude,test,h.scale hn,h.scale hn,h.scale hn,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  rw [show ∀ b d : ℝ, Real.exp (-K 0)*b*(Real.exp (-K 0)*d) =
      Real.exp (-K 0)^2*(b*d) from fun _ _ => by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Real.exp_pos _).le,Complex.ofReal_mul,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]
  rfl

theorem Regular.power (h : Regular N K) (hn : 0 < N) (hk : k ≤ N)
    (p : Eigen N (k-q) g) (s : Eigen N k f) (u : ¬ Set.EqOn g 0 (domain N))
    (v : ¬ Set.EqOn f 0 (domain N)) (A : ℂ → ℂ) :
    ‖amplitude N K g f A‖^2 = ‖transition N k q A‖^2 := by
  obtain ⟨c,hc⟩ := p.unique hn (by omega)
  obtain ⟨d,hd⟩ := s.unique hn hk
  rw [h.amplitude_eq hn]
  exact amplitude_scale (by rintro rfl; simp at hc; exact u hc)
    (by rintro rfl; simp at hd; exact v hd) hc hd _ _

theorem gram_wave (hn : 0 < N) (k : ℕ) :
    gram N (potential N) (wave N k) (wave N k) = mass N (N-k) := by
  rw [(regular N).diag hn]
  simp [potential]

theorem transition_eq (hn : 0 < N) (k q : ℕ) (A : ℂ → ℂ) :
    transition N k q A =
    test N (potential N) (wave N (k-q)) (wave N k) A /
      (Real.sqrt (mass N (N-(k-q)) * mass N (N-k)) : ℂ) := by
  rw [transition,amplitude,gram_wave hn,gram_wave hn,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (mass_pos hn _),abs_of_pos (mass_pos hn _)]

end
end Theory.Droplet.Flux.Position
