import FromAxioms.PhaseTransport

/-!
# Geometric phase of a rotating spin one-half

The first column is the spinor. The second column is zero so that
left multiplication implements the two-level Schrödinger dynamics.
The polar angle is θ and the slow-time variable is the azimuth.
-/
namespace FromAxioms.Adiabatic
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate

abbrev Two := Matrix (Fin 2) (Fin 2) ℂ
def k (θ : ℝ) := Real.sin (θ/2)^2
def up (θ : ℝ) : Two := !![Real.cos (θ/2),0;0,0]
def down (θ : ℝ) : Two := !![0,0;Real.sin (θ/2),0]
def spin (θ t : ℝ) : Two := phase (-k θ) t • up θ + phase (1-k θ) t • down θ
def velocity (θ t : ℝ) : Two :=
  (phase (-k θ) t * freq (-k θ)) • up θ + (phase (1-k θ) t * freq (1-k θ)) • down θ
def acceleration (θ t : ℝ) : Two :=
  (phase (-k θ) t * freq (-k θ) * freq (-k θ)) • up θ +
  (phase (1-k θ) t * freq (1-k θ) * freq (1-k θ)) • down θ

theorem spin_rate (θ t : ℝ) : HasDerivAt (spin θ) (velocity θ t) t :=
  ((phase_rate _ t).smul_const (up θ)).add ((phase_rate _ t).smul_const (down θ))

theorem velocity_rate (θ t : ℝ) : HasDerivAt (velocity θ) (acceleration θ t) t :=
  (((phase_rate _ t).mul_const _).smul_const (up θ)).add
    (((phase_rate _ t).mul_const _).smul_const (down θ))

theorem phase_cont (r : ℝ) : Continuous (phase r) :=
  continuous_iff_continuousAt.mpr fun t => (phase_rate _ t).continuousAt

theorem accel_cont (θ : ℝ) : Continuous (acceleration θ) := by
  have h₁ := phase_cont (-k θ)
  have h₂ := phase_cont (1-k θ)
  unfold acceleration
  fun_prop

def base : Two := !![1,0;0,0]

theorem phase_star (r t : ℝ) : conj (phase r t) * phase r t = 1 := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm]
  norm_num

theorem inner_spin (θ t : ℝ) (c d : ℂ) :
    (spin θ t)ᴴ * ((phase (-k θ) t * c) • up θ + (phase (1-k θ) t * d) • down θ) =
      (((Real.cos (θ/2):ℂ)^2 * c + (Real.sin (θ/2):ℂ)^2 * d) • base) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spin,up,down,base,Matrix.mul_apply,Fin.sum_univ_two,-Complex.ofReal_cos,-Complex.ofReal_sin]
  linear_combination
    (Real.cos (θ/2):ℂ)^2 * c * phase_star (-k θ) t +
    (Real.sin (θ/2):ℂ)^2 * d * phase_star (1-k θ) t


theorem trig (θ : ℝ) : (Real.sin (θ/2):ℂ)^2 + (Real.cos (θ/2):ℂ)^2 = 1 := by
  exact_mod_cast Real.sin_sq_add_cos_sq (θ/2)

theorem normalized (θ t : ℝ) : (spin θ t)ᴴ * spin θ t = base := by
  simpa only [mul_one,add_comm ((Real.cos (θ/2):ℂ)^2),trig,one_smul] using!
    inner_spin θ t 1 1

theorem parallel (θ t : ℝ) : (spin θ t)ᴴ * velocity θ t = 0 := by
  rw [velocity,inner_spin]
  suffices he : (Real.cos (θ/2):ℂ)^2 * freq (-k θ) + (Real.sin (θ/2):ℂ)^2 * freq (1-k θ) = 0 by
    rw [he,zero_smul]
  simp only [freq,k,Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_pow]
  linear_combination -Complex.I * (Real.sin (θ/2):ℂ)^2 * trig θ

theorem right_base (θ t : ℝ) : spin θ t * base = spin θ t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin,up,down,base,Matrix.mul_apply,Fin.sum_univ_two]

def rotating (θ t : ℝ) : Two := (2:ℂ) • (spin θ t * (spin θ t)ᴴ) - 1

theorem rotating_cont (θ : ℝ) : Continuous (rotating θ) := by
  have h : Continuous (spin θ) :=
    continuous_iff_continuousAt.mpr fun t => (spin_rate _ t).continuousAt
  exact ((continuous_const (y := (2:ℂ))).smul (h.matrix_mul h.matrix_conjTranspose)).sub continuous_const

theorem rotating_self (θ t : ℝ) : IsSelfAdjoint (rotating θ t) := by
  simp [IsSelfAdjoint,Matrix.star_eq_conjTranspose,rotating]

theorem eigen (θ t : ℝ) : rotating θ t * spin θ t = spin θ t := by
  rw [rotating,sub_mul,Matrix.smul_mul,Matrix.mul_assoc,normalized,right_base,one_mul,two_smul,
    add_sub_cancel_right]

theorem lower (θ t : ℝ) : rotating θ t * velocity θ t = -velocity θ t := by
  rw [rotating,sub_mul,Matrix.smul_mul,Matrix.mul_assoc,parallel,mul_zero,smul_zero,one_mul,zero_sub]


theorem azimuth (θ t : ℝ) : phase (1-k θ) t = phase 1 t * phase (-k θ) t :=
  phase_mul 1 (-k θ) t

theorem polar (θ : ℝ) : Real.cos θ = 1-2*k θ := by
  have he := Real.cos_two_mul (θ/2)
  rw [show 2*(θ/2) = θ by ring] at he
  unfold k
  linarith [Real.sin_sq_add_cos_sq (θ/2)]

/-- In Pauli coordinates the field has unit length and fixed polar angle. -/
theorem pauli (θ t : ℝ) : rotating θ t =
    !![(Real.cos θ:ℂ),Real.sin θ * conj (phase 1 t);
      Real.sin θ * phase 1 t,-(Real.cos θ:ℂ)] := by
  have hc : (Real.cos θ:ℂ) = 1 - 2*(Real.sin (θ/2):ℂ)^2 := by
    exact_mod_cast polar θ
  have hs : (Real.sin θ:ℂ) = 2*(Real.sin (θ/2):ℂ)*(Real.cos (θ/2):ℂ) := by
    have e := Real.sin_two_mul (θ/2)
    rw [show 2*(θ/2) = θ by ring] at e
    exact_mod_cast e
  have h₀ := phase_star (-k θ) t
  have h₁ := phase_star (1-k θ) t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rotating,Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.conjTranspose_apply] <;>
    simp [spin,up,down,
      -Complex.ofReal_cos,-Complex.ofReal_sin,hc,hs]
  · linear_combination 2*(Real.cos (θ/2):ℂ)^2 * h₀ + 2 * trig θ
  · rw [azimuth,map_mul]
    linear_combination 2*(Real.sin (θ/2):ℂ)*(Real.cos (θ/2):ℂ)*conj (phase 1 t) * h₀
  · rw [azimuth]
    linear_combination 2*(Real.sin (θ/2):ℂ)*(Real.cos (θ/2):ℂ)*phase 1 t * h₀
  · linear_combination (Real.sin (θ/2):ℂ)^2 * h₁


def angle (θ : ℝ) := -Real.pi * (1-Real.cos θ)

theorem whole_turn : phase 1 (2*Real.pi) = 1 := by
  simp [phase,freq,Complex.real_smul]

theorem endpoint (θ : ℝ) :
    spin θ (2*Real.pi) = Complex.exp (angle θ * Complex.I) • spin θ 0 := by
  have he : phase (-k θ) (2*Real.pi) = Complex.exp (angle θ * Complex.I) := by
    rw [phase,angle,polar]
    congr 1
    simp only [freq,Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_mul,
      Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  rw [spin,azimuth,whole_turn,one_mul,he,spin,phase_zero,phase_zero,one_smul,one_smul,smul_add]

/-- The spin returns with phase −π(1−cos θ), modulo a full turn,
after dividing out the dynamical phase of the positive-energy state. -/
theorem berry_phase (θ : ℝ) :
    Tendsto (fun R => phase R (2*Real.pi) •
      (evolution (rotating θ) R (2*Real.pi) * spin θ 0)) atTop
      (𝓝 (Complex.exp (angle θ * Complex.I) • spin θ 0)) := by
  rw [← endpoint]
  exact parallel_limit (rotating_cont θ) (rotating_self θ) (eigen θ) (lower θ)
    (spin_rate θ) (velocity_rate θ) (accel_cont θ) _ (by positivity)


end
end FromAxioms.Adiabatic
