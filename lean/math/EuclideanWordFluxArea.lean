import math.EuclideanWordFlux

/-!
# The area law of two-dimensional gauge theory

In the continuum theory on a circle, a Wilson-loop probe raises or lowers the electric flux by
one unit. Two probes separated by two transfer steps are therefore correlated through the
damping of a single unit of flux over that stretch of time. For U(1) the two-probe table is
`1/4 + exp (-τ) cos (x - y)/8`, and for SU(2) it is `1/4 + exp (-3τ) cos x cos y/16`, where
`τ = g² A` for the area `A` of one step. The correlation decays exponentially in the area
swept out between the probes: the area law, with the string tension fixed by the Casimir of
the fundamental flux.
-/
namespace Theory.EuclideanWord.Flux
noncomputable section
set_option autoImplicit false

open Filter Topology
open scoped InnerProductSpace ComplexConjugate

/-- Two insertions: the table is the overlap of the two probed vacua across two transfer
steps. -/
theorem pair_eq {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (M : Sample X H)
    (y x : X) : M.table [some y, some x] = ⟪M.A y M.Ω, M.T (M.T (M.A x M.Ω))⟫_ℂ := by
  have hT : ∀ a b, ⟪M.T a, b⟫_ℂ = ⟪a, M.T b⟫_ℂ := M.pos.1
  have hA : ∀ a b, ⟪M.A y a, b⟫_ℂ = ⟪a, M.A y b⟫_ℂ := (M.positive y).1
  show ⟪M.Ω, M.T (M.A y (M.T (M.T (M.A x (M.T M.Ω)))))⟫_ℂ = _
  rw [M.fixed, ← hT, M.fixed, ← hA]

/-! ## U(1) -/

section U1
variable {X : Type*}

/-- The flux basis vector `|m⟩` of the U(1) theory. -/
def ket (m : ℤ) : L2 ℤ := lp.single 2 m 1

theorem shift_ket (m : ℤ) : shift (fun m : ℤ => m + 1) succ_injective (ket m) = ket (m + 1) :=
  shift_single (fun m : ℤ => m + 1) succ_injective m 1

theorem back_ket (m : ℤ) : back (fun m : ℤ => m + 1) succ_injective (ket (m + 1)) = ket m :=
  back_single_of (fun m : ℤ => m + 1) succ_injective m 1

theorem diag_ket (d : ℤ → ℝ) (h1 : ∀ i, |d i| ≤ 1) (m : ℤ) :
    diag d h1 (ket m) = (d m : ℂ) • ket m :=
  diag_single d h1 m 1

theorem inner_ket_self (m : ℤ) : ⟪ket m, ket m⟫_ℂ = 1 := by
  rw [ket, lp.inner_single_left, lp.single_apply, Pi.single_eq_same, RCLike.inner_apply]
  simp

theorem inner_ket_ne {m n : ℤ} (h : m ≠ n) : ⟪ket m, ket n⟫_ℂ = 0 := by
  rw [ket, ket, lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne h, inner_zero_right]

theorem probe_ket (q : ℂ) :
    probe (fun m : ℤ => m + 1) succ_injective q (ket 0) =
      (1/2 : ℂ) • ket 0 + (q / 4) • ket 1 + (conj q / 4) • ket (-1) := by
  have h1 : back (fun m : ℤ => m + 1) succ_injective (ket 0) = ket (-1) := by
    simpa using back_ket (-1)
  rw [probe_apply, loop_apply, shift_ket, h1, zero_add]
  module

/-- The two-probe table of any U(1) flux model with transfer factors `d`. -/
theorem u1_pair (d : ℤ → ℝ) (h0 : ∀ i, 0 ≤ d i) (h1 : ∀ i, d i ≤ 1) (hd : d 0 = 1)
    (q : X → ℂ) (hq : ∀ x, ‖q x‖ ≤ 1) (y x : X) :
    (model (fun m : ℤ => m + 1) succ_injective d h0 h1 0 hd q hq).table [some y, some x] =
      1/4 + (conj (q y) * q x * (d 1 : ℂ) ^ 2 + q y * conj (q x) * (d (-1) : ℂ) ^ 2) / 16 := by
  rw [pair_eq]
  have hΩ : (model (fun m : ℤ => m + 1) succ_injective d h0 h1 0 hd q hq).Ω = ket 0 := rfl
  have hA : ∀ z, (model (fun m : ℤ => m + 1) succ_injective d h0 h1 0 hd q hq).A z (ket 0) =
      (1/2 : ℂ) • ket 0 + (q z / 4) • ket 1 + (conj (q z) / 4) • ket (-1) :=
    fun z => probe_ket (q z)
  have hT : ∀ i : ℤ, (model (fun m : ℤ => m + 1) succ_injective d h0 h1 0 hd q hq).T (ket i) =
      (d i : ℂ) • ket i :=
    fun i => diag_ket d (fun i => abs_le_one (h0 i) (h1 i)) i
  rw [hΩ, hA, hA]
  simp only [map_add, map_smul, hT, smul_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_ket_self, inner_ket_ne (show (0:ℤ) ≠ 1 by norm_num),
    inner_ket_ne (show (0:ℤ) ≠ -1 by norm_num), inner_ket_ne (show (1:ℤ) ≠ 0 by norm_num),
    inner_ket_ne (show (1:ℤ) ≠ -1 by norm_num), inner_ket_ne (show (-1:ℤ) ≠ 0 by norm_num),
    inner_ket_ne (show (-1:ℤ) ≠ 1 by norm_num), mul_zero, add_zero, zero_add, mul_one, hd,
    Complex.ofReal_one, map_div₀, map_one, map_ofNat, Complex.conj_conj]
  ring

theorem phase_mul (x y : ℝ) :
    conj (phase y) * phase x = Complex.exp (((y - x : ℝ) : ℂ) * Complex.I) := by
  rw [phase, phase, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem phase_pair (x y : ℝ) :
    conj (phase y) * phase x + phase y * conj (phase x) = ((2 * Real.cos (x - y) : ℝ) : ℂ) := by
  have h : phase y * conj (phase x) = conj (conj (phase y) * phase x) := by
    rw [map_mul, Complex.conj_conj]
  rw [h, Complex.add_conj, phase_mul, Complex.exp_ofReal_mul_I_re, ← Real.cos_neg, neg_sub]

/-- **Area law, U(1).** In the continuum theory two probes `(1 + cos (Θ - x))/2` and
`(1 + cos (Θ - y))/2`, two transfer steps apart, have the table
`1/4 + exp (-τ) cos (x - y)/8`. -/
theorem u1Limit_pair (τ : ℝ) (hτ : 0 ≤ τ) (x y : ℝ) :
    (u1Limit τ hτ).table [some y, some x] =
      ((1/4 + Real.exp (-τ) * Real.cos (x - y) / 8 : ℝ) : ℂ) := by
  rw [u1Limit, u1_pair]
  have e : ∀ m : ℤ, m ^ 2 = 1 →
      ((Real.exp (-(τ * ((m : ℝ) ^ 2 / 2))) : ℝ) : ℂ) ^ 2 = (Real.exp (-τ) : ℂ) := by
    intro m hm
    have hm' : (m : ℝ) ^ 2 = 1 := by exact_mod_cast hm
    rw [hm', ← Complex.ofReal_pow, ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  rw [e 1 (by norm_num), e (-1) (by norm_num),
    show conj (phase y) * phase x * (Real.exp (-τ) : ℂ) + phase y * conj (phase x) *
      (Real.exp (-τ) : ℂ) = (conj (phase y) * phase x + phase y * conj (phase x)) *
        (Real.exp (-τ) : ℂ) by ring, phase_pair]
  push_cast
  ring

end U1

/-! ## SU(2) -/

section SU2
variable {X : Type*}

/-- The flux basis vector of spin `j/2` in the SU(2) theory. -/
def ketN (j : ℕ) : L2 ℕ := lp.single 2 j 1

theorem inner_ketN_self (j : ℕ) : ⟪ketN j, ketN j⟫_ℂ = 1 := by
  rw [ketN, lp.inner_single_left, lp.single_apply, Pi.single_eq_same, RCLike.inner_apply]
  simp

theorem inner_ketN_ne {j k : ℕ} (h : j ≠ k) : ⟪ketN j, ketN k⟫_ℂ = 0 := by
  rw [ketN, ketN, lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne h, inner_zero_right]

theorem probe_ketN (c : ℂ) :
    probe Nat.succ Nat.succ_injective c (ketN 0) = (1/2 : ℂ) • ketN 0 + (c / 4) • ketN 1 := by
  have h1 : back Nat.succ Nat.succ_injective (ketN 0) = 0 :=
    back_single_not Nat.succ Nat.succ_injective 0 1 fun ⟨j, hj⟩ => Nat.succ_ne_zero j hj
  have h2 : shift Nat.succ Nat.succ_injective (ketN 0) = ketN 1 :=
    shift_single Nat.succ Nat.succ_injective 0 1
  rw [probe_apply, loop_apply, h1, h2, smul_zero, add_zero]
  module

/-- The two-probe table of any SU(2) flux model with transfer factors `d`. -/
theorem su2_pair (d : ℕ → ℝ) (h0 : ∀ i, 0 ≤ d i) (h1 : ∀ i, d i ≤ 1) (hd : d 0 = 1)
    (q : X → ℂ) (hq : ∀ x, ‖q x‖ ≤ 1) (y x : X) :
    (model Nat.succ Nat.succ_injective d h0 h1 0 hd q hq).table [some y, some x] =
      1/4 + conj (q y) * q x * (d 1 : ℂ) ^ 2 / 16 := by
  rw [pair_eq]
  have hΩ : (model Nat.succ Nat.succ_injective d h0 h1 0 hd q hq).Ω = ketN 0 := rfl
  have hA : ∀ z, (model Nat.succ Nat.succ_injective d h0 h1 0 hd q hq).A z (ketN 0) =
      (1/2 : ℂ) • ketN 0 + (q z / 4) • ketN 1 :=
    fun z => probe_ketN (q z)
  have hT : ∀ i : ℕ, (model Nat.succ Nat.succ_injective d h0 h1 0 hd q hq).T (ketN i) =
      (d i : ℂ) • ketN i :=
    fun i => diag_single d (fun i => abs_le_one (h0 i) (h1 i)) i 1
  rw [hΩ, hA, hA]
  simp only [map_add, map_smul, hT, smul_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_ketN_self, inner_ketN_ne (show (0:ℕ) ≠ 1 by norm_num),
    inner_ketN_ne (show (1:ℕ) ≠ 0 by norm_num), mul_zero, add_zero, zero_add, mul_one, hd,
    Complex.ofReal_one, map_div₀, map_one, map_ofNat]
  ring

/-- **Area law, SU(2).** In the continuum theory two probes `(1 + cos x cos Θ)/2` and
`(1 + cos y cos Θ)/2`, two transfer steps apart, have the table
`1/4 + exp (-3τ) cos x cos y/16`. -/
theorem su2Limit_pair (τ : ℝ) (hτ : 0 ≤ τ) (x y : ℝ) :
    (su2Limit τ hτ).table [some y, some x] =
      ((1/4 + Real.exp (-(3 * τ)) * Real.cos x * Real.cos y / 16 : ℝ) : ℂ) := by
  rw [su2Limit, su2_pair]
  have e : ∀ j : ℕ, j = 1 →
      ((Real.exp (-(τ * ((j : ℝ) * (j + 2) / 2))) : ℝ) : ℂ) ^ 2 =
        (Real.exp (-(3 * τ)) : ℂ) := by
    intro j hj
    subst hj
    rw [← Complex.ofReal_pow, ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  rw [e 1 rfl, strength, strength, Complex.conj_ofReal]
  push_cast
  ring

end SU2

end
end Theory.EuclideanWord.Flux
