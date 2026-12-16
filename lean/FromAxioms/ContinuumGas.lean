import FromAxioms.BoseIntegral

/-! # Photon and spinless Bose gases in the continuum

Inputs are the isotropic phase-space measure d³k/(2π)³ per polarization,
the Bose occupation at zero chemical potential and energy temperature
T = k_B T_phys. This calculation starts after passage to the continuum.
-/
namespace FromAxioms.ContinuumGas
open Real Set MeasureTheory BoseIntegral
noncomputable section
variable {c h T m : ℝ}

/-- The measure of an angular-frequency shell times the energy per mode.
The first factor counts both helicities. -/
def photon (h c T ω : ℝ) :=
  2 * (4*π * (ω/c)^2 / ((2*π)^3*c)) * (h*ω / (exp (h*ω/T)-1))

theorem planck (h c T ω : ℝ) :
    photon h c T ω = h*ω^3 / (π^2*c^3*(exp (h*ω/T)-1)) := by
  unfold photon
  have hp := pi_pos
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  field_simp
  ring

theorem four : BoseIntegral.zeta 4 = π^4/90 := by
  have e := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  have f (x : ℝ) : x ^ (4 : ℝ) = x ^ (4 : ℕ) := by
    exact_mod_cast Real.rpow_natCast x 4
  simpa [BoseIntegral.zeta, f] using e.tsum_eq

theorem density (hh : 0 < h) (ht : 0 < T) (c : ℝ) :
    (∫ ω in Ioi (0:ℝ), photon h c T ω) = π^2*T^4/(15*h^3*c^3) := by
  have f : photon h c T = fun x => h/(π^2*c^3) * weight 4 (h/T) x := by
    funext x
    rw [planck, weight, show (4:ℝ)-1 = 3 by norm_num,
      show x ^ (3:ℝ) = x ^ (3:ℕ) by exact_mod_cast Real.rpow_natCast x 3,
      div_mul_eq_mul_div (h) T x]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have g : Gamma 4 = 6 := by
    norm_num [show (4:ℝ) = (↑(3:ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial, Nat.factorial]
  rw [f,integral_const_mul,BoseIntegral.integral (by norm_num) (div_pos hh ht),
    four,g,show (h/T) ^ (4:ℝ) = (h/T) ^ (4:ℕ) by exact_mod_cast Real.rpow_natCast (h/T) 4]
  have hp := pi_pos
  field_simp
  ring

/-- Isotropic pressure and the outward energy flux. The polar cosine
is uniform on [-1,1] with density one half. -/
theorem angular (u c : ℝ) :
    u/2 * (∫ z : ℝ in (-1)..1, z^2) = u/3 ∧
    c*u/2 * (∫ z : ℝ in (0)..1, z) = c*u/4 := by
  rw [integral_pow, integral_id]
  constructor <;> norm_num <;> ring

/-- Momentum shell measure after E = p²/(2m), with no spin multiplicity. -/
def excited (m h T E : ℝ) :=
  4*π*m*√(2*m*E)/(2*π*h)^3 / (exp (E/T)-1)

theorem critical (hm : 0 < m) (hh : 0 < h) (ht : 0 < T) :
    (∫ E in Ioi (0:ℝ), excited m h T E) =
      BoseIntegral.zeta (3/2) * (m*T/(2*π*h^2)) ^ (3/2:ℝ) := by
  have f : excited m h T =
      fun x => (4*π*m*√(2*m)/(2*π*h)^3) * weight (3/2) (1/T) x := by
    funext x
    rw [excited, weight, Real.sqrt_mul (by positivity), show (3:ℝ)/2-1 = 1/2 by norm_num,
      ← Real.sqrt_eq_rpow, div_mul_eq_mul_div 1 T x, one_mul]
    ring
  have g : Gamma (3/2) = √π / 2 := by
    rw [show (3:ℝ)/2 = 1/2+1 by norm_num, Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]
    ring
  have p (x : ℝ) (hx : 0 < x) : x ^ (3/2:ℝ) = x * √x := by
    rw [show (3:ℝ)/2 = 1+1/2 by norm_num, rpow_add hx, rpow_one, sqrt_eq_rpow]
  rw [f,integral_const_mul,BoseIntegral.integral (by norm_num) (by positivity),g,
    p _ (by positivity),p _ (by positivity), Real.sqrt_div (by norm_num),Real.sqrt_one,
    Real.sqrt_div (by positivity),Real.sqrt_mul hm.le,Real.sqrt_mul (by positivity) (h^2),
    Real.sqrt_sq hh.le,Real.sqrt_mul (by norm_num) m,Real.sqrt_mul (by norm_num) π]
  have hπ := pi_pos
  field_simp
  ring_nf
  simp [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt hπ.le]
  ring

theorem dimension (d : ℕ) (hd : 0 < d) (ht : 0 < T) :
    IntegrableOn (weight (d/2) (1/T)) (Ioi 0) ↔ 2 < d := by
  rw [integrable_iff (by positivity) (by positivity),lt_div_iff₀ (by norm_num),one_mul]
  norm_cast

/-- Number conservation and complementary slackness. A nonempty ground
mode pins the excited gas to saturation. -/
theorem condensate {total cap gas ground : ℝ} (h : total = gas + ground)
    (hs : gas ≤ cap) (hg : 0 ≤ ground) (hc : ground*(cap-gas) = 0) :
    ground = max 0 (total - cap) := by
  rcases mul_eq_zero.mp hc with e|e
  · rw [max_eq_left (by linarith)]
    exact e
  · rw [max_eq_right (by linarith)]
    linarith
end
end FromAxioms.ContinuumGas
