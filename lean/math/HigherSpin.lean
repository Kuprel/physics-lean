import math.Forces

/-!
# Step 9, every spin at once: which carriers can make a long-range force

The page's Step 9 quotes Weinberg's 1964 argument. Add one low-energy massless carrier of
spin `j` to any collision. Physics gives the factor by which the amplitude changes (the
"soft factor"). It also says that a change of frame shifts the carrier's polarization by a
multiple of its momentum. The answer must not depend on the frame.

`Forces.lean` works this out for spins 1, 2 and 3 with real polarization tensors. This file
does it for every spin in one go, in the form physicists use. A carrier of helicity `j` has
the polarization tensor `e ⊗ e ⊗ ... ⊗ e` with `j` copies of one complex vector `e`, so the
tensor contracted with `j` copies of a momentum `p` is `(e·p) ^ j`.

What is assumed and what is proved:

* Assumed, from quantum field theory: the soft factor is the sum of
  `w * (e·p) ^ j / (q·p)` over the particles of the collision, and a change of frame sends
  `e` to `e + c q`.
* Proved: `soft_shift_iff` and `invariant_iff` turn "the answer does not depend on the
  frame" into `j` plain equations. For spin 1 the single equation is conservation of charge
  (`spin_one_charge_conservation`). For a head-on collision of two kinds of particle, at any
  angle except 0 and a half turn, spin 2 forces the two couplings to be equal
  (`spin_two_equivalence_principle`, and for any number of kinds that can scatter pairwise
  `spin_two_equivalence_principle_many`), and every spin from 3 up forces both couplings to
  vanish (`no_force_of_spin_three_or_more`). `carrier_menu` puts the three cases in one statement.
-/

namespace Theory.HigherSpin

noncomputable section

/-! ## Helpers for vectors with four components -/

/-- Entry 0 of a list of four. -/
theorem vec4_0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := Forces.vec4_0 a b c d

/-- Entry 1 of a list of four. -/
theorem vec4_1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := Forces.vec4_1 a b c d

/-- Entry 2 of a list of four. -/
theorem vec4_2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := Forces.vec4_2 a b c d

/-- Entry 3 of a list of four. -/
theorem vec4_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := Forces.vec4_3 a b c d

/-- To prove something for all four indices, prove it for 0, 1, 2 and 3. -/
theorem forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ n, P n := Forces.forall_fin4 h0 h1 h2 h3

/-! ## The soft factor -/

/-- The product of two spacetime vectors `(t, x, y, z)`, with signs `(-, +, +, +)`.
The entries are complex numbers because polarization vectors are complex. -/
def mink (a b : Fin 4 → ℂ) : ℂ := -(a 0 * b 0) + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

/-- The spacetime product of two vectors written out entry by entry. -/
theorem mink_vec (a0 a1 a2 a3 b0 b1 b2 b3 : ℂ) :
    mink ![a0, a1, a2, a3] ![b0, b1, b2, b3] = -(a0 * b0) + a1 * b1 + a2 * b2 + a3 * b3 :=
  rfl

/-- The spacetime product respects sums and multiples in its second slot. -/
theorem mink_add_smul (a e q : Fin 4 → ℂ) (c : ℂ) :
    mink a (e + c • q) = mink a e + c * mink a q := by
  simp only [mink, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The soft factor for a carrier of spin `j`: the factor by which the amplitude of a
collision changes when one extra low-energy carrier comes out with momentum `q` and
polarization vector `e`. Particle `n` has momentum `p n`. The number `w n` is its coupling
to the carrier, counted with a plus sign if the particle leaves and a minus sign if it
enters. -/
def soft (j : ℕ) {ι : Type*} [Fintype ι] (w : ι → ℂ) (p : ι → Fin 4 → ℂ)
    (q e : Fin 4 → ℂ) : ℂ :=
  ∑ n, w n * mink (p n) e ^ j / mink (p n) q

/-- The demand of relativity. A change of frame shifts the polarization `e` by a multiple
of the carrier's momentum `q`. The soft factor must not notice. -/
def Invariant (j : ℕ) {ι : Type*} [Fintype ι] (w : ι → ℂ) (p : ι → Fin 4 → ℂ)
    (q e : Fin 4 → ℂ) : Prop :=
  ∀ c : ℂ, soft j w p q (e + c • q) = soft j w p q e

/-! ## The algebra: the change of the soft factor is a polynomial in the shift -/

/-- One term of the soft factor, expanded in powers of the shift `c`. This is the binomial
theorem with the term that has no `c` removed. -/
theorem shift_term (j : ℕ) (a b c : ℂ) (hb : b ≠ 0) :
    (a + c * b) ^ j / b - a ^ j / b
      = ∑ m ∈ Finset.range j,
          (j.choose (m + 1) : ℂ) * (a ^ (j - (m + 1)) * b ^ m) * c ^ (m + 1) := by
  have hsplit : (c * b + a) ^ j
      = ∑ m ∈ Finset.range j, (c * b) ^ (m + 1) * a ^ (j - (m + 1)) * (j.choose (m + 1) : ℂ)
        + a ^ j := by
    rw [add_pow, Finset.sum_range_succ']
    simp
  rw [add_comm a (c * b), hsplit, add_div, add_sub_cancel_right, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [div_eq_mul_inv]
  linear_combination
    (c ^ (m + 1) * b ^ m * a ^ (j - (m + 1)) * (j.choose (m + 1) : ℂ)) * mul_inv_cancel₀ hb

/-- The change of the whole soft factor under a shift `c`, expanded in powers of `c`.
The coefficient of `c ^ (m + 1)` is a binomial number times one sum over the particles. -/
theorem shift_sum {ι : Type*} [Fintype ι] (j : ℕ) (w a b : ι → ℂ) (hb : ∀ n, b n ≠ 0)
    (c : ℂ) :
    ∑ n, w n * (a n + c * b n) ^ j / b n - ∑ n, w n * a n ^ j / b n
      = ∑ m ∈ Finset.range j,
          (j.choose (m + 1) : ℂ) * (∑ n, w n * a n ^ (j - (m + 1)) * b n ^ m) * c ^ (m + 1) := by
  have h1 : ∀ n, w n * (a n + c * b n) ^ j / b n - w n * a n ^ j / b n
      = ∑ m ∈ Finset.range j,
          (j.choose (m + 1) : ℂ) * (w n * a n ^ (j - (m + 1)) * b n ^ m) * c ^ (m + 1) := by
    intro n
    have h := shift_term j (a n) (b n) c (hb n)
    calc w n * (a n + c * b n) ^ j / b n - w n * a n ^ j / b n
        = w n * ((a n + c * b n) ^ j / b n - a n ^ j / b n) := by ring
      _ = w n * ∑ m ∈ Finset.range j,
            (j.choose (m + 1) : ℂ) * (a n ^ (j - (m + 1)) * b n ^ m) * c ^ (m + 1) := by
          rw [h]
      _ = ∑ m ∈ Finset.range j,
            (j.choose (m + 1) : ℂ) * (w n * a n ^ (j - (m + 1)) * b n ^ m) * c ^ (m + 1) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by ring
  calc ∑ n, w n * (a n + c * b n) ^ j / b n - ∑ n, w n * a n ^ j / b n
      = ∑ n, (w n * (a n + c * b n) ^ j / b n - w n * a n ^ j / b n) := by
        rw [Finset.sum_sub_distrib]
    _ = ∑ n, ∑ m ∈ Finset.range j,
          (j.choose (m + 1) : ℂ) * (w n * a n ^ (j - (m + 1)) * b n ^ m) * c ^ (m + 1) :=
        Finset.sum_congr rfl fun n _ => h1 n
    _ = ∑ m ∈ Finset.range j, ∑ n,
          (j.choose (m + 1) : ℂ) * (w n * a n ^ (j - (m + 1)) * b n ^ m) * c ^ (m + 1) :=
        Finset.sum_comm
    _ = ∑ m ∈ Finset.range j,
          (j.choose (m + 1) : ℂ) * (∑ n, w n * a n ^ (j - (m + 1)) * b n ^ m) * c ^ (m + 1) :=
        Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum, Finset.sum_mul]

/-- The change of the soft factor, written as a polynomial in the shift. The number `S m`
stands for the sum over the particles that multiplies `c ^ (m + 1)`. -/
def shiftPoly (j : ℕ) (S : ℕ → ℂ) : Polynomial ℂ :=
  ∑ m ∈ Finset.range j,
    Polynomial.C ((j.choose (m + 1) : ℂ) * S m) * Polynomial.X ^ (m + 1)

/-- The value of the polynomial at a shift `c`. -/
theorem shiftPoly_eval (j : ℕ) (S : ℕ → ℂ) (c : ℂ) :
    (shiftPoly j S).eval c
      = ∑ m ∈ Finset.range j, (j.choose (m + 1) : ℂ) * S m * c ^ (m + 1) := by
  simp only [shiftPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

/-- The coefficients of the polynomial. -/
theorem shiftPoly_coeff (j : ℕ) (S : ℕ → ℂ) (m : ℕ) (hm : m < j) :
    (shiftPoly j S).coeff (m + 1) = (j.choose (m + 1) : ℂ) * S m := by
  simp only [shiftPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single m]
  · simp
  · intro x _ hx
    split_ifs with h
    · omega
    · exact mul_zero _
  · intro hmem
    exact absurd (Finset.mem_range.mpr hm) hmem

/-- **The algebra behind the argument.** Take numbers `a n`, `b n` and weights `w n`, with no
`b n` equal to zero. The sum of `w n * (a n + c * b n) ^ j / b n` is the same for every `c`
exactly when `j` sums vanish, one for each power of `c` from 1 to `j`. The proof reads the
difference as a polynomial in `c`. A polynomial that vanishes for every `c` has all its
coefficients equal to zero. -/
theorem soft_shift_iff {ι : Type*} [Fintype ι] (j : ℕ) (w a b : ι → ℂ)
    (hb : ∀ n, b n ≠ 0) :
    (∀ c : ℂ, ∑ n, w n * (a n + c * b n) ^ j / b n = ∑ n, w n * a n ^ j / b n) ↔
      ∀ r, 1 ≤ r → r ≤ j → ∑ n, w n * a n ^ (j - r) * b n ^ (r - 1) = 0 := by
  constructor
  · intro h r hr1 hrj
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    have hm : m < j := by omega
    have hQ : shiftPoly j (fun m => ∑ n, w n * a n ^ (j - (m + 1)) * b n ^ m) = 0 := by
      apply Polynomial.zero_of_eval_zero
      intro c
      have e1 := shiftPoly_eval j (fun m => ∑ n, w n * a n ^ (j - (m + 1)) * b n ^ m) c
      have e2 := shift_sum j w a b hb c
      rw [h c, sub_self] at e2
      exact e1.trans e2.symm
    have hcoeff :=
      shiftPoly_coeff j (fun m => ∑ n, w n * a n ^ (j - (m + 1)) * b n ^ m) m hm
    rw [hQ, Polynomial.coeff_zero] at hcoeff
    have hch : (j.choose (m + 1) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hS := (mul_eq_zero.mp hcoeff.symm).resolve_left hch
    rw [Nat.add_sub_cancel]
    exact hS
  · intro h c
    have key := shift_sum j w a b hb c
    have hz : ∑ m ∈ Finset.range j,
        (j.choose (m + 1) : ℂ) * (∑ n, w n * a n ^ (j - (m + 1)) * b n ^ m) * c ^ (m + 1)
          = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hmj : m < j := Finset.mem_range.mp hm
      have h1 := h (m + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at h1
      rw [h1, mul_zero, zero_mul]
    rw [hz] at key
    exact sub_eq_zero.mp key

/-! ## What relativity demands, for every spin -/

/-- **The demand of relativity, spelled out.** For a carrier of spin `j`, the soft factor is
the same in every frame exactly when `j` sums over the particles vanish. In the sum number
`r` each particle contributes its coupling times `(e·p) ^ (j - r) * (q·p) ^ (r - 1)`. -/
theorem invariant_iff {ι : Type*} [Fintype ι] (j : ℕ) (w : ι → ℂ) (p : ι → Fin 4 → ℂ)
    (q e : Fin 4 → ℂ) (hq : ∀ n, mink (p n) q ≠ 0) :
    Invariant j w p q e ↔
      ∀ r, 1 ≤ r → r ≤ j →
        ∑ n, w n * mink (p n) e ^ (j - r) * mink (p n) q ^ (r - 1) = 0 := by
  have h := soft_shift_iff j w (fun n => mink (p n) e) (fun n => mink (p n) q) hq
  simp only [Invariant, soft, mink_add_smul]
  exact h

/-- The same statement with the two exponents named: one sum for each pair `s`, `t` with
`s + t + 1 = j`. -/
theorem invariant_iff_exponents {ι : Type*} [Fintype ι] (j : ℕ) (w : ι → ℂ)
    (p : ι → Fin 4 → ℂ) (q e : Fin 4 → ℂ) (hq : ∀ n, mink (p n) q ≠ 0) :
    Invariant j w p q e ↔
      ∀ s t, s + t + 1 = j → ∑ n, w n * mink (p n) e ^ s * mink (p n) q ^ t = 0 := by
  rw [invariant_iff j w p q e hq]
  constructor
  · intro h s t hst
    have h1 := h (t + 1) (by omega) (by omega)
    have e1 : j - (t + 1) = s := by omega
    rw [e1, Nat.add_sub_cancel] at h1
    exact h1
  · intro h r hr1 hrj
    exact h (j - r) (r - 1) (by omega)

/-- **Spin 0: no condition.** The soft factor of a spin-0 carrier does not contain the
polarization at all. -/
theorem soft_zero_const {ι : Type*} [Fintype ι] (w : ι → ℂ) (p : ι → Fin 4 → ℂ)
    (q e e' : Fin 4 → ℂ) : soft 0 w p q e = soft 0 w p q e' := by
  simp only [soft, pow_zero]

/-- **Spin 0: nothing is required.** The demand of relativity holds for every choice of
couplings. Nothing restricts a spin-0 carrier, and nothing protects it either. This is the
page's "Spin 0: no protection". -/
theorem spin_zero_no_condition {ι : Type*} [Fintype ι] (w : ι → ℂ) (p : ι → Fin 4 → ℂ)
    (q e : Fin 4 → ℂ) : Invariant 0 w p q e := by
  intro c
  simp only [soft, pow_zero]

/-- **Spin 1 needs a conserved charge.** For a massless spin-1 carrier the answer is the
same in every frame exactly when the charges that leave the collision add up to the charges
that enter. Here `w n` is the charge of particle `n`, with a minus sign if it enters. -/
theorem spin_one_charge_conservation {ι : Type*} [Fintype ι] (w : ι → ℂ)
    (p : ι → Fin 4 → ℂ) (q e : Fin 4 → ℂ) (hq : ∀ n, mink (p n) q ≠ 0) :
    Invariant 1 w p q e ↔ ∑ n, w n = 0 := by
  rw [invariant_iff 1 w p q e hq]
  constructor
  · intro h
    have h1 := h 1 le_rfl le_rfl
    simp only [Nat.sub_self, pow_zero, mul_one] at h1
    exact h1
  · intro h r hr1 hr2
    obtain rfl : r = 1 := le_antisymm hr2 hr1
    simp only [Nat.sub_self, pow_zero, mul_one]
    exact h

/-- **Spin 2 in general.** For a massless spin-2 carrier the demand of relativity is two
equations. The coupling-weighted total momentum, leaving minus entering, must have zero
product with the polarization `e` and with the carrier's momentum `q`. -/
theorem spin_two_conditions {ι : Type*} [Fintype ι] (w : ι → ℂ) (p : ι → Fin 4 → ℂ)
    (q e : Fin 4 → ℂ) (hq : ∀ n, mink (p n) q ≠ 0) :
    Invariant 2 w p q e ↔
      (∑ n, w n * mink (p n) e = 0 ∧ ∑ n, w n * mink (p n) q = 0) := by
  rw [invariant_iff_exponents 2 w p q e hq]
  constructor
  · intro h
    have h1 := h 1 0 (by norm_num)
    have h2 := h 0 1 (by norm_num)
    simp only [pow_zero, pow_one, mul_one] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ s t hst
    have hs : s = 0 ∨ s = 1 := by omega
    rcases hs with rfl | rfl
    · have ht : t = 1 := by omega
      subst ht
      simp only [pow_zero, pow_one, mul_one]
      exact h2
    · have ht : t = 0 := by omega
      subst ht
      simp only [pow_zero, pow_one, mul_one]
      exact h1

/-! ## A real collision of two kinds of particle -/

/-- Particle `a` going in along the x axis with energy `Ea` and momentum `k`. -/
def pA (Ea k : ℝ) : Fin 4 → ℂ := ![(Ea : ℂ), (k : ℂ), 0, 0]

/-- Particle `b` going in the opposite way with energy `Eb`. -/
def pB (Eb k : ℝ) : Fin 4 → ℂ := ![(Eb : ℂ), -(k : ℂ), 0, 0]

/-- Particle `a` coming out, deflected by the angle `θ`. -/
def pA' (Ea k θ : ℝ) : Fin 4 → ℂ :=
  ![(Ea : ℂ), (k : ℂ) * (Real.cos θ : ℂ), (k : ℂ) * (Real.sin θ : ℂ), 0]

/-- Particle `b` coming out, opposite to `a`. -/
def pB' (Eb k θ : ℝ) : Fin 4 → ℂ :=
  ![(Eb : ℂ), -((k : ℂ) * (Real.cos θ : ℂ)), -((k : ℂ) * (Real.sin θ : ℂ)), 0]

/-- A low-energy massless carrier moving up the z axis. -/
def qUp : Fin 4 → ℂ := ![1, 0, 0, 1]

/-- The polarization vector of a carrier moving up the z axis and spinning about it. -/
def pol : Fin 4 → ℂ := ![0, 1, Complex.I, 0]

/-- The number `cos θ + i sin θ`. -/
def phase (θ : ℝ) : ℂ := (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I

/-- The four momenta of the collision: `a` and `b` go in, `a` and `b` come out. -/
def momenta (Ea Eb k θ : ℝ) : Fin 4 → Fin 4 → ℂ :=
  ![pA Ea k, pB Eb k, pA' Ea k θ, pB' Eb k θ]

/-- The couplings of the four particles to the carrier: `ga` for kind `a` and `gb` for kind
`b`, with a minus sign for the two that enter. -/
def weights (ga gb : ℂ) : Fin 4 → ℂ := ![-ga, -gb, ga, gb]

/-- **The polarization is a physical one.** It is at right angles to the carrier's momentum,
its tensor powers have no trace, and the carrier is massless. -/
theorem polarization_is_physical : mink pol qUp = 0 ∧ mink pol pol = 0 ∧ mink qUp qUp = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [pol, qUp, mink_vec]
    ring
  · simp only [pol, mink_vec]
    linear_combination Complex.I_mul_I
  · simp only [qUp, mink_vec]
    ring

/-- **Energy and momentum are conserved in the collision.** -/
theorem momentum_conserved (Ea Eb k θ : ℝ) :
    pA Ea k + pB Eb k = pA' Ea k θ + pB' Eb k θ := by
  funext i
  revert i
  refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp only [Pi.add_apply, pA, pB, pA', pB', vec4_0, vec4_1, vec4_2, vec4_3] <;> ring

/-- The product of the incoming momentum of `a` with the carrier's momentum. -/
theorem mink_pA_q (Ea k : ℝ) : mink (pA Ea k) qUp = -(Ea : ℂ) := by
  simp only [pA, qUp, mink_vec]
  ring

/-- The product of the incoming momentum of `b` with the carrier's momentum. -/
theorem mink_pB_q (Eb k : ℝ) : mink (pB Eb k) qUp = -(Eb : ℂ) := by
  simp only [pB, qUp, mink_vec]
  ring

/-- The product of the outgoing momentum of `a` with the carrier's momentum. -/
theorem mink_pA'_q (Ea k θ : ℝ) : mink (pA' Ea k θ) qUp = -(Ea : ℂ) := by
  simp only [pA', qUp, mink_vec]
  ring

/-- The product of the outgoing momentum of `b` with the carrier's momentum. -/
theorem mink_pB'_q (Eb k θ : ℝ) : mink (pB' Eb k θ) qUp = -(Eb : ℂ) := by
  simp only [pB', qUp, mink_vec]
  ring

/-- The product of the incoming momentum of `a` with the polarization. -/
theorem mink_pA_pol (Ea k : ℝ) : mink (pA Ea k) pol = (k : ℂ) := by
  simp only [pA, pol, mink_vec]
  ring

/-- The product of the incoming momentum of `b` with the polarization. -/
theorem mink_pB_pol (Eb k : ℝ) : mink (pB Eb k) pol = -(k : ℂ) := by
  simp only [pB, pol, mink_vec]
  ring

/-- The product of the outgoing momentum of `a` with the polarization. -/
theorem mink_pA'_pol (Ea k θ : ℝ) : mink (pA' Ea k θ) pol = (k : ℂ) * phase θ := by
  simp only [pA', pol, mink_vec, phase]
  ring

/-- The product of the outgoing momentum of `b` with the polarization. -/
theorem mink_pB'_pol (Eb k θ : ℝ) : mink (pB' Eb k θ) pol = -((k : ℂ) * phase θ) := by
  simp only [pB', pol, mink_vec, phase]
  ring

/-- The imaginary part of `cos θ + i sin θ` is `sin θ`. -/
theorem phase_im (θ : ℝ) : (phase θ).im = Real.sin θ := by
  rw [phase, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_im,
    Complex.ofReal_re, Complex.I_re, Complex.I_im]
  ring

/-- If the particles are really deflected, `cos θ + i sin θ` is not 1. -/
theorem phase_ne_one (θ : ℝ) (hθ : Real.sin θ ≠ 0) : phase θ ≠ 1 := by
  intro h
  have him := phase_im θ
  rw [h, Complex.one_im] at him
  exact hθ him.symm

/-- If the angle `θ` is neither 0 nor a half turn, `cos θ + i sin θ` is not -1. -/
theorem phase_ne_neg_one (θ : ℝ) (hθ : Real.sin θ ≠ 0) : phase θ ≠ -1 := by
  intro h
  have him := phase_im θ
  rw [h, Complex.neg_im, Complex.one_im, neg_zero] at him
  exact hθ him.symm

/-- If the angle `θ` is neither 0 nor a half turn, the square of `cos θ + i sin θ` is not 1. -/
theorem phase_sq_ne_one (θ : ℝ) (hθ : Real.sin θ ≠ 0) : phase θ ^ 2 ≠ 1 := by
  intro h
  have h2 : (phase θ - 1) * (phase θ + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact phase_ne_one θ hθ (sub_eq_zero.mp h3)
  · have h4 : phase θ = -1 := by linear_combination h3
    exact phase_ne_neg_one θ hθ h4

/-- No particle of the collision moves along the carrier, so no denominator of the soft
factor is zero. -/
theorem momenta_q_ne_zero (Ea Eb k θ : ℝ) (hEa : 0 < Ea) (hEb : 0 < Eb) :
    ∀ n, mink (momenta Ea Eb k θ n) qUp ≠ 0 := by
  have ha : (Ea : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hEa.ne'
  have hb : (Eb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hEb.ne'
  refine forall_fin4 ?_ ?_ ?_ ?_
  · show mink (pA Ea k) qUp ≠ 0
    rw [mink_pA_q]
    exact neg_ne_zero.mpr ha
  · show mink (pB Eb k) qUp ≠ 0
    rw [mink_pB_q]
    exact neg_ne_zero.mpr hb
  · show mink (pA' Ea k θ) qUp ≠ 0
    rw [mink_pA'_q]
    exact neg_ne_zero.mpr ha
  · show mink (pB' Eb k θ) qUp ≠ 0
    rw [mink_pB'_q]
    exact neg_ne_zero.mpr hb

/-- Every sum that the demand of relativity asks about, worked out for this collision. -/
theorem collision_sum (Ea Eb k θ : ℝ) (ga gb : ℂ) (s t : ℕ) :
    ∑ n, weights ga gb n * mink (momenta Ea Eb k θ n) pol ^ s
        * mink (momenta Ea Eb k θ n) qUp ^ t
      = (k : ℂ) ^ s * (phase θ ^ s - 1) *
          (ga * (-(Ea : ℂ)) ^ t + (-1) ^ s * gb * (-(Eb : ℂ)) ^ t) := by
  rw [Fin.sum_univ_four]
  simp only [weights, momenta, vec4_0, vec4_1, vec4_2, vec4_3, mink_pA_q, mink_pB_q,
    mink_pA'_q, mink_pB'_q, mink_pA_pol, mink_pB_pol, mink_pA'_pol, mink_pB'_pol]
  ring

/-- The demand of relativity for this collision and a carrier of spin `j`, as plain
equations between numbers. -/
theorem invariant_collision_iff (Ea Eb k θ : ℝ) (ga gb : ℂ) (hEa : 0 < Ea) (hEb : 0 < Eb)
    (j : ℕ) :
    Invariant j (weights ga gb) (momenta Ea Eb k θ) qUp pol ↔
      ∀ s t, s + t + 1 = j →
        (k : ℂ) ^ s * (phase θ ^ s - 1) *
          (ga * (-(Ea : ℂ)) ^ t + (-1) ^ s * gb * (-(Eb : ℂ)) ^ t) = 0 := by
  rw [invariant_iff_exponents j _ _ _ _ (momenta_q_ne_zero Ea Eb k θ hEa hEb)]
  constructor
  · intro h s t hst
    have h1 := h s t hst
    rw [collision_sum] at h1
    exact h1
  · intro h s t hst
    rw [collision_sum]
    exact h s t hst

/-- **Spin 1 asks nothing more of this collision.** Each particle leaves with the charge it
came in with, so charge is conserved whatever the two charges are. A spin-1 carrier may
couple to different particles with different strengths. -/
theorem spin_one_no_constraint_here (Ea Eb k θ : ℝ) (ga gb : ℂ) :
    Invariant 1 (weights ga gb) (momenta Ea Eb k θ) qUp pol := by
  intro c
  simp only [soft, mink_add_smul, Fin.sum_univ_four, weights, momenta, vec4_0, vec4_1, vec4_2,
    vec4_3, mink_pA_q, mink_pB_q, mink_pA'_q, mink_pB'_q, mink_pA_pol, mink_pB_pol,
    mink_pA'_pol, mink_pB'_pol]
  ring

/-- **Spin 2: all things fall alike.** Two kinds of particle collide head on and are
deflected. A massless spin-2 carrier gives the same answer in every frame exactly when it
couples to both kinds with one strength. This is the equivalence principle. -/
theorem spin_two_equivalence_principle (Ea Eb k θ : ℝ) (ga gb : ℂ) (hEa : 0 < Ea)
    (hEb : 0 < Eb) (hk : k ≠ 0) (hθ : Real.sin θ ≠ 0) :
    Invariant 2 (weights ga gb) (momenta Ea Eb k θ) qUp pol ↔ ga = gb := by
  rw [invariant_collision_iff Ea Eb k θ ga gb hEa hEb 2]
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hz := phase_ne_one θ hθ
  constructor
  · intro h
    have h1 := h 1 0 (by norm_num)
    have h2 : (k : ℂ) * (phase θ - 1) * (ga - gb) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd h4 hkc
      · exact absurd (sub_eq_zero.mp h4) hz
    · exact sub_eq_zero.mp h3
  · intro hg s t hst
    rw [hg]
    have hs : s = 0 ∨ s = 1 := by omega
    rcases hs with rfl | rfl
    · ring
    · have ht : t = 0 := by omega
      subst ht
      ring

/-- **Spin 2: all things fall alike, for any number of kinds.** Take kinds of particle
labelled by `i`, with couplings `g i` and energies `E i`, and suppose every two kinds `i` and
`j` can meet in the head-on collision above (momentum `k i j`, angle `θ i j`, deflected). A
massless spin-2 carrier gives the same answer in every frame for all these collisions
exactly when all the couplings are equal: `g 1 = g 2 = ... = g n`. -/
theorem spin_two_equivalence_principle_many {κ : Type*} (g : κ → ℂ) (E : κ → ℝ)
    (hE : ∀ i, 0 < E i) (k θ : κ → κ → ℝ) (hk : ∀ i j, k i j ≠ 0)
    (hθ : ∀ i j, Real.sin (θ i j) ≠ 0) :
    (∀ i j, Invariant 2 (weights (g i) (g j)) (momenta (E i) (E j) (k i j) (θ i j)) qUp pol)
      ↔ ∀ i j, g i = g j :=
  ⟨fun h i j => (spin_two_equivalence_principle _ _ _ _ _ _ (hE i) (hE j) (hk i j)
      (hθ i j)).mp (h i j),
    fun h i j => (spin_two_equivalence_principle _ _ _ _ _ _ (hE i) (hE j) (hk i j)
      (hθ i j)).mpr (h i j)⟩

/-- **Spin 3 and up: nothing.** For the same collision, at any angle except 0 and a half turn,
and every spin `j` from 3 up, a massless carrier gives the same answer in every frame only if it
couples to neither kind of particle. So no carrier of spin 3 or more can produce a long-range
force. This is the page's "Spin 3 and up: nothing", for all those spins at once. -/
theorem no_force_of_spin_three_or_more (Ea Eb k θ : ℝ) (ga gb : ℂ) (hEa : 0 < Ea)
    (hEb : 0 < Eb) (hk : k ≠ 0) (hθ : Real.sin θ ≠ 0) (j : ℕ) (hj : 3 ≤ j) :
    Invariant j (weights ga gb) (momenta Ea Eb k θ) qUp pol ↔ (ga = 0 ∧ gb = 0) := by
  rw [invariant_collision_iff Ea Eb k θ ga gb hEa hEb j]
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have ha : (Ea : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hEa.ne'
  have hb : (Eb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hEb.ne'
  have hab : (Ea : ℂ) + (Eb : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hz1 := phase_ne_one θ hθ
  have hz2 := phase_sq_ne_one θ hθ
  constructor
  · intro h
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
    have h1 := h 1 (m + 1) (by omega)
    have h2 := h 2 m (by omega)
    have hk1 : (k : ℂ) ^ 1 * (phase θ ^ 1 - 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 1 hkc) (by rw [pow_one]; exact sub_ne_zero.mpr hz1)
    have hk2 : (k : ℂ) ^ 2 * (phase θ ^ 2 - 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hkc) (sub_ne_zero.mpr hz2)
    have f1 := (mul_eq_zero.mp h1).resolve_left hk1
    have f2 := (mul_eq_zero.mp h2).resolve_left hk2
    have f3 : ga * (-(Ea : ℂ)) ^ m * ((Ea : ℂ) + (Eb : ℂ)) = 0 := by
      linear_combination (-1 : ℂ) * f1 + (Eb : ℂ) * f2
    have hA : (-(Ea : ℂ)) ^ m ≠ 0 := pow_ne_zero m (neg_ne_zero.mpr ha)
    have hB : (-(Eb : ℂ)) ^ m ≠ 0 := pow_ne_zero m (neg_ne_zero.mpr hb)
    have hga : ga = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp f3).resolve_right hab)).resolve_right hA
    have f4 : gb * (-(Eb : ℂ)) ^ m = 0 := by
      rw [hga] at f2
      linear_combination f2
    exact ⟨hga, (mul_eq_zero.mp f4).resolve_right hB⟩
  · intro hg s t _
    rw [hg.1, hg.2]
    ring

/-- **The menu of Step 9 in one statement.** For the collision of two kinds of particle, at any
angle except 0 and a half turn, and a massless carrier of spin `j ≥ 1`, the answer is the same
in every frame in exactly three cases. Spin 1, with any couplings. Spin 2, with one coupling for
both kinds. Or no coupling at all. -/
theorem carrier_menu (Ea Eb k θ : ℝ) (ga gb : ℂ) (hEa : 0 < Ea) (hEb : 0 < Eb)
    (hk : k ≠ 0) (hθ : Real.sin θ ≠ 0) (j : ℕ) (hj : 1 ≤ j) :
    Invariant j (weights ga gb) (momenta Ea Eb k θ) qUp pol ↔
      (j = 1 ∨ (j = 2 ∧ ga = gb) ∨ (ga = 0 ∧ gb = 0)) := by
  have hcases : j = 1 ∨ j = 2 ∨ 3 ≤ j := by omega
  rcases hcases with h1 | h2 | h3
  · subst h1
    exact ⟨fun _ => Or.inl rfl, fun _ => spin_one_no_constraint_here Ea Eb k θ ga gb⟩
  · subst h2
    rw [spin_two_equivalence_principle Ea Eb k θ ga gb hEa hEb hk hθ]
    constructor
    · intro h
      exact Or.inr (Or.inl ⟨rfl, h⟩)
    · rintro (h | h | h)
      · exact absurd h (by norm_num)
      · exact h.2
      · rw [h.1, h.2]
  · rw [no_force_of_spin_three_or_more Ea Eb k θ ga gb hEa hEb hk hθ j h3]
    constructor
    · intro h
      exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact absurd h (by omega)
      · exact absurd h.1 (by omega)
      · exact h

end

end Theory.HigherSpin
