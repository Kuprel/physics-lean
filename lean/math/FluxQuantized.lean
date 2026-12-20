import math.FluxTransition
import math.FluxFarField

/-!
# The moment of a quantized translating hole

Take the same calibrated harmonic moment of the two disks at each
allowed position. Multiplication by this symbol raises the polynomial
degree. The actual matrix element is an integral over allowed positions
and contains the ratio of two incomplete Gaussian masses.
-/
namespace Theory.Droplet.Flux.Position
noncomputable section
set_option autoImplicit false
open MeasureTheory Complex

def symbol (N q : ℕ) (z : ℂ) := far (geometry N z) N q

def coefficient (N q : ℕ) : ℝ :=
  -shapeFactor (cell N) q * (-(Real.sqrt N)⁻¹)^q / Real.sqrt q

def quantized (N k q : ℕ) := transition N k q (symbol N q)

variable {N k q : ℕ}

theorem symbol_eq (hn : 0 < N) (hq : 0 < q) (z : ℂ) :
    symbol N q z = (coefficient N q : ℂ) * z^q := by
  rw [symbol,geometry,far_hole hn hq,position,units_eq hn,Complex.real_smul,mul_pow,
    coefficient]
  push_cast
  ring

theorem coefficient_sq (N q : ℕ) :
    coefficient N q ^ 2 = shapeFactor (cell N) q ^ 2 / (N:ℝ)^q / q := by
  rw [coefficient,div_pow,mul_pow,neg_sq,← pow_mul,Nat.mul_comm q,pow_mul,neg_sq,
    inv_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),inv_pow,div_eq_mul_inv]
  ring

theorem action (hn : 0 < N) (hk : k ≤ N) (hd : q ≤ k) (hq : 0 < q) (z : ℂ) :
    symbol N q z * wave N k z = (coefficient N q : ℂ) * wave N (k-q) z := by
  rw [symbol_eq hn hq,wave,wave,show N-(k-q) = N-k+q by omega,pow_add]
  ring

theorem selection (hn : 0 < N) (hk : k ≤ N) (hd : q ≤ k) (hq : 0 < q)
    {l : ℕ} (hl : l ≤ N) (d : l ≠ k-q) :
    test N (potential N) (wave N l) (wave N k) (symbol N q) = 0 := by
  unfold test
  simp_rw [action hn hk hd hq]
  have p : Set.EqOn (wave N l) (fun z => (1:ℂ) * wave N l z) (domain N) := by intro z _; simp
  rw [gram_scale (w := wave N (k-q)) (d := ↑(coefficient N q)) p (Set.eqOn_refl _ _),
    (regular N).orthogonal hn hl (by omega) d (wave_eigen hl) (wave_eigen (by omega)),mul_zero]

theorem test_symbol (hn : 0 < N) (hk : k ≤ N) (hd : q ≤ k) (hq : 0 < q) :
    test N (potential N) (wave N (k-q)) (wave N k) (symbol N q) =
      (coefficient N q : ℂ) * mass N (N-k+q) := by
  unfold test
  simp_rw [action hn hk hd hq]
  have p : Set.EqOn (wave N (k-q)) (fun z => (1:ℂ) * wave N (k-q) z) (domain N) := by intro z _; simp
  rw [gram_scale (w := wave N (k-q)) (d := ↑(coefficient N q)) p (Set.eqOn_refl _ _),gram_wave hn,map_one,one_mul,show N-(k-q) = N-k+q by omega]

theorem quantized_eq (hn : 0 < N) (hk : k ≤ N) (hd : q ≤ k) (hq : 0 < q) :
    quantized N k q = ((coefficient N q * Real.sqrt (mass N (N-k+q) / mass N (N-k)):ℝ):ℂ) := by
  have f := mass_pos hn (N-k+q)
  rw [quantized,transition_eq hn,test_symbol hn hk hd hq,
    show N-(k-q) = N-k+q by omega,← ofReal_mul,← ofReal_div]
  congr 1
  rw [Real.sqrt_div f.le,Real.sqrt_mul f.le,← div_div]
  have h := Real.sqrt_pos.mpr f
  rw [mul_div_assoc,show mass N (N-k+q) / Real.sqrt (mass N (N-k+q)) = Real.sqrt (mass N (N-k+q)) by
    rw [div_eq_iff h.ne',← sq,Real.sq_sqrt f.le],mul_div_assoc]

theorem quantized_power (hn : 0 < N) (hk : k ≤ N) (hd : q ≤ k) (hq : 0 < q) :
    ‖quantized N k q‖^2 = (shapeFactor (cell N) q ^ 2 *
      (((N-k+1).ascFactorial q:ℝ)/(N:ℝ)^q) / q) *
      (share N (N-k+q) / share N (N-k)) := by
  have b := mass_pos hn (N-k)
  have c := mass_pos hn (N-k+q)
  rw [quantized_eq hn hk hd hq,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    mul_pow,coefficient_sq,Real.sq_sqrt (by positivity),share,share,mass_ladder]
  have u := Husimi.massAt_pos (N-k)
  have t : 0 < ((N-k+1).ascFactorial q:ℝ) := by positivity
  field_simp

end
end Theory.Droplet.Flux.Position
