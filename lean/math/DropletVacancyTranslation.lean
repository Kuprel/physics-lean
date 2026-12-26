import math.DropletVacancyAction
import math.DropletVacancySeries
import math.DropletCellTranslation
import math.FluxWaves
import math.OrbitalWindow

/-!
# A whole-plane vacancy and its common translation oscillator

Read a hole functional on the truncated exponential. The raw
charge waves are the same monomials as on the position disk,
now measured on the full plane. Restore a common translation
by the exponential of the collective dipole. The finite upper
level terminates this series exactly.
-/
namespace Theory.Droplet.Vacancy
noncomputable section
set_option autoImplicit false
open Finset

variable {N m k : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def column (N k : ℕ) := state N (N-k)

def wave (x : Hole N) (z : ℂ) := x (fun i => (-z)^i.val / i.val.factorial)

theorem wave_eq (N k : ℕ) :
    wave (column N k) = Flux.Position.wave N k := by
  funext z
  rw [wave,column,state_apply (Nat.sub_le N k),Flux.Position.wave]
  simp only
  rw [mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast (Nat.factorial_pos (N-k)).ne' : ((N-k).factorial:ℂ) ≠ 0),
    ← mul_pow,neg_mul_neg,one_mul]

theorem raw_mass (h : k ≤ N) : Cell.mass (wave (column N k)) = raw N k := by
  rw [Cell.mass,raw,ite_eq_left h,wave_eq]
  have e (z : ℂ) : ‖Flux.Position.wave N k z‖^2 * PlaneGaussian.gaussian z =
      Husimi.weightAt (N-k) z := by
    rw [Flux.Position.wave,norm_pow,Husimi.weightAt,← pow_mul,Nat.mul_comm]
  simp_rw [e]
  rw [Husimi.weightAt_total,Husimi.massAt,mul_div_cancel_left₀ _ Real.pi_ne_zero]

def layer (P : Hole N →ₗ[ℂ] H) (x : Hole N) (r : ℕ) :=
  ((Cell.width N:ℂ)^r / r.factorial) • P ((jump N 1 ^ r) x)

def restore (P : Hole N →ₗ[ℂ] H) (x : Hole N) := Cell.polynomial (layer P x) N

def powers (P : Hole N →ₗ[ℂ] H) (k : ℕ) := ‖P (column N k)‖^2

theorem center (P : Hole N →ₗ[ℂ] H) (x : Hole N) : restore P x 0 = P x := by
  rw [restore,Cell.polynomial,sum_eq_single_of_mem 0 (mem_range_succ_iff.mpr (Nat.zero_le _))]
  · simp [layer]
  intro r _ hr
  simp [zero_pow hr]

theorem layer_sq (n : 0 < N) (P : Hole N →ₗ[ℂ] H) (h : k ≤ N) (r : ℕ) :
    (r.factorial:ℝ) * ‖layer P (column N k) r‖^2 =
    if r ≤ k then (N:ℝ)⁻¹^r / r.factorial * powers P (k-r) else 0 := by
  rw [layer,column,shift_state]
  split
  next b =>
    rw [powers,column,show N-(k-r) = N-k+r by omega,norm_smul,norm_div,norm_pow,
      Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,mul_pow,div_pow,
      ← pow_mul |Cell.width N|,Nat.mul_comm r,pow_mul,sq_abs,Cell.width_sq n]
    field_simp
  next b =>
    rw [outside (by omega : N < N-k+r),map_zero]
    simp

theorem restore_mass (n : 0 < N) (P : Hole N →ₗ[ℂ] H) (h : k ≤ N) :
    Cell.mass (restore P (column N k)) = shift (N:ℝ)⁻¹ (powers P) k := by
  rw [restore,(Cell.gram_integral _ _).2,shift]
  simp_rw [layer_sq n P h]
  rw [← sum_filter]
  have e : (range (N+1)).filter (fun r => r ≤ k) = range (k+1) := by
    ext r
    simp only [mem_filter,mem_range_succ_iff]
    omega
  rw [e]

def Preserves (P : Hole N →ₗ[ℂ] H) : Prop :=
  ∀ k ≤ N, Cell.mass (restore P (column N k)) = Cell.mass (wave (column N k))

theorem preserves_iff (n : 0 < N) (P : Hole N →ₗ[ℂ] H) :
    Preserves P ↔ ∀ k ≤ N, powers P k = weight N k := by
  rw [Preserves,← show (∀ k ≤ N, shift (N:ℝ)⁻¹ (powers P) k = raw N k) ↔
    (∀ k ≤ N, powers P k = weight N k) from local_recover]
  exact forall_congr' fun _ => forall_congr' fun h => by rw [restore_mass n P h,raw_mass h]

end
end Theory.Droplet.Vacancy
