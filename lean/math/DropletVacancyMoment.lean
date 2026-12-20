import math.DropletVacancyBasis

/-!
# Centered harmonic moments of the vacancy

Before removing translations, displace each occupied coordinate
by minus the mean. The binomial expansion uses powers of the
collective dipole. On one vacancy it gives two terms, one for
all N+1 levels and one for the missing level.
-/
namespace Theory.Droplet.Vacancy
noncomputable section
set_option autoImplicit false
open Finset

def offset (N : ℕ) : ℂ := -(N:ℂ)⁻¹

def moment (N q : ℕ) : Module.End ℂ (Hole N) :=
  ∑ r ∈ range (q+1), ((q.choose r:ℂ) * offset N ^ r) •
    (jump N (q-r) * (jump N 1 ^ r))

def harmonic (N q : ℕ) : ℂ :=
  ((N:ℂ)+1) * offset N ^ q - (offset N + -1)^q

theorem jump_scalar (N m j : ℕ) :
    jump N j (state N m) =
      (((N:ℂ)+1)*0^j - (-1:ℂ)^j) • state N (m+j) := by
  rcases j.eq_zero_or_pos with h|h
  · simp [h,jump_zero]
  rw [jump_state _ _ h,zero_pow h.ne',mul_zero,zero_sub]

theorem moment_state (N m q : ℕ) :
    moment N q (state N m) = harmonic N q • state N (m+q) := by
  have a : harmonic N q =
      ((N:ℂ)+1) * (offset N + 0)^q - (offset N + -1)^q := by rw [harmonic,add_zero]
  rw [moment,LinearMap.sum_apply,a,add_pow,add_pow,mul_sum,← sum_sub_distrib,sum_smul]
  apply sum_congr rfl
  intro r d
  have h := mem_range_succ_iff.mp d
  rw [LinearMap.smul_apply,Module.End.mul_apply,shift_state,jump_scalar,smul_smul,
    Nat.add_assoc,Nat.add_sub_of_le h]
  congr 1
  ring

theorem mean_vanishes {N : ℕ} (n : 0 < N) : harmonic N 1 = 0 := by
  have : (N:ℂ) ≠ 0 := by exact_mod_cast n.ne'
  rw [harmonic,offset,pow_one,pow_one]
  field_simp
  ring

theorem before_center (N m q : ℕ) :
    moment N q (state N m) = harmonic N q • (jump N 1 ^ q) (state N m) := by
  rw [moment_state,shift_state]

theorem as_shift (N q : ℕ) :
    moment N q = harmonic N q • (jump N 1 ^ q) := by
  apply LinearMap.ext
  intro x
  rw [expand x,map_sum,map_sum]
  apply sum_congr rfl
  intro m _
  rw [map_smul,map_smul,LinearMap.smul_apply,before_center]

end
end Theory.Droplet.Vacancy
