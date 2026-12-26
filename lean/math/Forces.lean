import Mathlib
import math.Irreducible

/-!
# Step 9: the menu of forces

The page's Step 9 rests on three cited results: Weinberg's 1964 argument about
low-energy ("soft") carriers of a long-range force, the uniqueness of the field
equation for a massless spin-2 field, and the range of a force with a massive carrier.
This file proves the mathematical core of each one.

What is assumed and what is proved:

* Part 1 takes from physics the *form* of the soft factor (how the chance of a collision
  changes when one extra low-energy carrier comes out) and the fact that a change of frame
  shifts the carrier's polarization by a multiple of its momentum. It then proves:
  spin 1 forces conservation of charge, spin 2 forces one coupling for everything
  (all things fall alike), and spin 3 allows no coupling at all.
* Part 2 takes the most general second-order field equation that can be written down
  for a symmetric field in flat spacetime and proves that conservation of the source
  plus gauge invariance leave exactly one: the linearized Einstein equation. Conservation
  alone leaves two free numbers (`conserved_not_gauge_invariant`).
  The same is done for spin 1, which gives Maxwell's equations.
* Part 3 checks that a carrier of mass `m` gives a force of range `ħ / (m c)`. It takes as
  input the static radial field equation `φ'' + (2 / r) φ' = μ² φ` with `μ = m c / ħ`,
  proves that its solutions that die away far from the source are multiples of
  `e^{-μ r} / r` (`decaying_radial_solution`), and reads off the range.
* Part 4 proves claims the step makes in passing: gravity's ripples and light both travel
  at the top speed (one plane wave at a time), a spin-0 carrier cannot see light, spin-1 and
  spin-2 exchange have opposite signs, and the mixing numbers of carriers that carry charge
  obey the laws of a Lie algebra.

Not proved here: that soft factors have this form (quantum field theory), and the step
from the linearized equation to Einstein's full equation (Deser 1970, Lovelock 1971).
-/

namespace Theory.Forces

noncomputable section

/-! ## Helpers for vectors with four components -/

theorem vec4_0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
theorem vec4_1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
theorem vec4_2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
theorem vec4_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

/-- To prove something for all four indices, prove it for 0, 1, 2 and 3. -/
theorem forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ n, P n := by
  intro n
  fin_cases n
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-! ## Part 1. Low-energy carriers (Weinberg 1964) -/

section Soft

variable {ι : Type*} [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]

/-! ### Spin 1: charge is conserved -/

/-- Spin 1. The factor by which the amplitude of a collision changes when one extra
low-energy carrier of spin 1 comes out with momentum `q` and polarization `ε`.
`s n` is +1 for a particle that leaves and -1 for one that enters, `e n` is its coupling
to the carrier, `p n` is its momentum, and `B` is the product of two spacetime vectors. -/
def soft1 (B : LinearMap.BilinForm ℝ V) (s e : ι → ℝ) (p : ι → V) (q ε : V) : ℝ :=
  ∑ n, s n * e n * (B (p n) ε / B (p n) q)

/-- A change of frame turns the polarization `ε` into `ε + c q`. The soft factor then
changes by `c` times the total charge that leaves minus the total charge that enters. -/
theorem soft1_shift (B : LinearMap.BilinForm ℝ V) (s e : ι → ℝ) (p : ι → V) (q : V)
    (hq : ∀ n, B (p n) q ≠ 0) (ε : V) (c : ℝ) :
    soft1 B s e p q (ε + c • q) = soft1 B s e p q ε + c * ∑ n, s n * e n := by
  simp only [soft1]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h := hq n
  rw [map_add, map_smul, smul_eq_mul]
  linear_combination (s n * e n * c) * mul_inv_cancel₀ h

/-- **Spin 1 forces conservation of charge.** The answer does not depend on the frame
exactly when the charges that leave add up to the charges that enter. -/
theorem charge_conservation (B : LinearMap.BilinForm ℝ V) (s e : ι → ℝ) (p : ι → V) (q : V)
    (hq : ∀ n, B (p n) q ≠ 0) :
    (∀ (ε : V) (c : ℝ), soft1 B s e p q (ε + c • q) = soft1 B s e p q ε) ↔
      ∑ n, s n * e n = 0 := by
  constructor
  · intro h
    have h1 := h 0 1
    rw [soft1_shift B s e p q hq] at h1
    linarith
  · intro h ε c
    rw [soft1_shift B s e p q hq, h, mul_zero, add_zero]

/-! ### Spin 2: one coupling for everything -/

/-- Spin 2. The soft factor for a carrier of spin 2 with polarization tensor `ε`.
`g n` is the strength with which particle `n` couples to the carrier. -/
def soft2 (B : LinearMap.BilinForm ℝ V) (s g : ι → ℝ) (p : ι → V) (q : V)
    (ε : V → V → ℝ) : ℝ :=
  ∑ n, s n * g n * (ε (p n) (p n) / B (p n) q)

/-- What a change of frame does to a spin-2 polarization:
`ε(a, b)` becomes `ε(a, b) + (q·a)(λ·b) + (λ·a)(q·b)`. -/
def shift2 (B : LinearMap.BilinForm ℝ V) (q lam : V) (ε : V → V → ℝ) : V → V → ℝ :=
  fun a b => ε a b + B q a * B lam b + B lam a * B q b

/-- The soft factor changes by twice the product of `λ` with the coupling-weighted total
momentum, leaving minus entering. -/
theorem soft2_shift (B : LinearMap.BilinForm ℝ V) (hB : ∀ a b, B a b = B b a)
    (s g : ι → ℝ) (p : ι → V) (q : V) (hq : ∀ n, B (p n) q ≠ 0) (ε : V → V → ℝ) (lam : V) :
    soft2 B s g p q (shift2 B q lam ε)
      = soft2 B s g p q ε + 2 * B lam (∑ n, (s n * g n) • p n) := by
  simp only [soft2, shift2]
  rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h := hq n
  rw [map_smul, smul_eq_mul, hB q (p n)]
  linear_combination (2 * s n * g n * B lam (p n)) * mul_inv_cancel₀ h

/-- The demand of relativity for one low-energy carrier of momentum `q`: the soft factor
must not change under the shifts `λ` that keep the polarization allowed (`λ·q = 0`). -/
def Invariant2 (B : LinearMap.BilinForm ℝ V) (s g : ι → ℝ) (p : ι → V) (q : V) : Prop :=
  ∀ (ε : V → V → ℝ) (lam : V), B lam q = 0 →
    soft2 B s g p q (shift2 B q lam ε) = soft2 B s g p q ε

/-- For one carrier momentum `q` the demand holds exactly when the coupling-weighted total
momentum is a multiple of `q`. -/
theorem invariant2_iff (B : LinearMap.BilinForm ℝ V) (hB : ∀ a b, B a b = B b a)
    (hnd : ∀ v, (∀ lam, B lam v = 0) → v = 0)
    (s g : ι → ℝ) (p : ι → V) (q : V) (hq : ∀ n, B (p n) q ≠ 0) :
    Invariant2 B s g p q ↔ ∃ κ : ℝ, ∑ n, (s n * g n) • p n = κ • q := by
  have hiff : Invariant2 B s g p q ↔
      ∀ lam, B lam q = 0 → B lam (∑ n, (s n * g n) • p n) = 0 := by
    constructor
    · intro h lam hlam
      have h1 := h (fun _ _ => 0) lam hlam
      rw [soft2_shift B hB s g p q hq] at h1
      linarith
    · intro h ε lam hlam
      rw [soft2_shift B hB s g p q hq, h lam hlam, mul_zero, add_zero]
  rw [hiff]
  constructor
  · intro h
    by_cases hq0 : q = 0
    · refine ⟨0, ?_⟩
      rw [zero_smul]
      exact hnd _ fun lam => h lam (by rw [hq0, map_zero])
    · obtain ⟨m, hm⟩ : ∃ m, B m q ≠ 0 := by
        by_contra hcon
        exact hq0 (hnd q fun lam => not_not.mp fun hne => hcon ⟨lam, hne⟩)
      refine ⟨B m (∑ n, (s n * g n) • p n) / B m q, ?_⟩
      rw [← sub_eq_zero]
      apply hnd
      intro lam
      have h1 := h (lam - (B lam q / B m q) • m) (by
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        linear_combination (-(B lam q)) * mul_inv_cancel₀ hm)
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul] at h1 ⊢
      linear_combination h1
  · rintro ⟨κ, hκ⟩ lam hlam
    rw [hκ, map_smul, smul_eq_mul, hlam, mul_zero]

/-- If the demand holds for two carrier momenta that point in different directions, the
coupling-weighted total momentum vanishes: `Σ s g p = 0`. -/
theorem momentum_condition (B : LinearMap.BilinForm ℝ V) (hB : ∀ a b, B a b = B b a)
    (hnd : ∀ v, (∀ lam, B lam v = 0) → v = 0)
    (s g : ι → ℝ) (p : ι → V) (q q' : V)
    (hindep : ∀ a b : ℝ, a • q + b • q' = 0 → a = 0 ∧ b = 0)
    (hq : ∀ n, B (p n) q ≠ 0) (hq' : ∀ n, B (p n) q' ≠ 0)
    (h : Invariant2 B s g p q) (h' : Invariant2 B s g p q') :
    ∑ n, (s n * g n) • p n = 0 := by
  obtain ⟨κ, hκ⟩ := (invariant2_iff B hB hnd s g p q hq).mp h
  obtain ⟨κ', hκ'⟩ := (invariant2_iff B hB hnd s g p q' hq').mp h'
  have h0 : κ • q + (-κ') • q' = 0 := by
    rw [neg_smul, ← hκ, ← hκ']
    abel
  rw [hκ, (hindep κ (-κ') h0).1, zero_smul]

/-- Two kinds of particle, `a` and `b`, collide. `a` goes from momentum `p₁` to `p₃` and `b`
from `p₂` to `p₄`. Energy and momentum are conserved, and something is deflected. If the
coupling-weighted total momentum vanishes, the two kinds have the same coupling. -/
theorem equal_coupling_of_scattering (ga gb : ℝ) (p₁ p₂ p₃ p₄ : V)
    (hcons : p₁ + p₂ = p₃ + p₄) (hdefl : p₁ ≠ p₃)
    (hsoft : (-ga) • p₁ + (-gb) • p₂ + ga • p₃ + gb • p₄ = 0) : ga = gb := by
  have h4 : p₄ = p₁ + p₂ - p₃ := by rw [hcons]; abel
  have key : (ga - gb) • (p₃ - p₁) = 0 := by
    rw [h4] at hsoft
    rw [← hsoft]
    module
  rcases smul_eq_zero.mp key with h | h
  · linarith
  · exact absurd (sub_eq_zero.mp h).symm hdefl

/-- **Spin 2 forces the equivalence principle.** If a massless spin-2 carrier couples to two
kinds of particle that can scatter off each other, and the result does not depend on the
frame, the two couplings are equal. Everything feels the carrier with the same strength. -/
theorem equivalence_principle (B : LinearMap.BilinForm ℝ V) (hB : ∀ a b, B a b = B b a)
    (hnd : ∀ v, (∀ lam, B lam v = 0) → v = 0)
    (ga gb : ℝ) (p₁ p₂ p₃ p₄ q q' : V)
    (hcons : p₁ + p₂ = p₃ + p₄) (hdefl : p₁ ≠ p₃)
    (hindep : ∀ a b : ℝ, a • q + b • q' = 0 → a = 0 ∧ b = 0)
    (hq : ∀ n, B (![p₁, p₂, p₃, p₄] n) q ≠ 0) (hq' : ∀ n, B (![p₁, p₂, p₃, p₄] n) q' ≠ 0)
    (h : Invariant2 B ![-1, -1, 1, 1] ![ga, gb, ga, gb] ![p₁, p₂, p₃, p₄] q)
    (h' : Invariant2 B ![-1, -1, 1, 1] ![ga, gb, ga, gb] ![p₁, p₂, p₃, p₄] q') :
    ga = gb := by
  have hsum := momentum_condition B hB hnd ![-1, -1, 1, 1] ![ga, gb, ga, gb]
    ![p₁, p₂, p₃, p₄] q q' hindep hq hq' h h'
  rw [Fin.sum_univ_four] at hsum
  simp only [vec4_0, vec4_1, vec4_2, vec4_3] at hsum
  refine equal_coupling_of_scattering ga gb p₁ p₂ p₃ p₄ hcons hdefl ?_
  rw [← hsum]
  module

/-- The other direction, so that nothing is hidden: with one coupling for everything and momentum conserved,
the demand of relativity is met for every carrier momentum with a finite soft factor (`B (p n) q ≠ 0`). -/
theorem universal_coupling_invariant (B : LinearMap.BilinForm ℝ V) (hB : ∀ a b, B a b = B b a)
    (s : ι → ℝ) (g₀ : ℝ) (p : ι → V) (q : V) (hq : ∀ n, B (p n) q ≠ 0)
    (hcons : ∑ n, s n • p n = 0) : Invariant2 B s (fun _ => g₀) p q := by
  intro ε lam _
  rw [soft2_shift B hB s _ p q hq]
  have hsum : ∑ n, (s n * g₀) • p n = g₀ • ∑ n, s n • p n := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [smul_smul, mul_comm]
  rw [hsum, hcons, smul_zero, map_zero, mul_zero, add_zero]

/-! ### Spin 3: no coupling at all -/

/-- Spin 3. The soft factor for a carrier of spin 3. -/
def soft3 (B : LinearMap.BilinForm ℝ V) (s g : ι → ℝ) (p : ι → V) (q : V)
    (ε : V → V → V → ℝ) : ℝ :=
  ∑ n, s n * g n * (ε (p n) (p n) (p n) / B (p n) q)

/-- What a change of frame does to a spin-3 polarization: it adds `q` times a symmetric
tensor built from two vectors `λ` and `μ`, symmetrized over the three slots. -/
def shift3 (B : LinearMap.BilinForm ℝ V) (q lam mu : V) (ε : V → V → V → ℝ) :
    V → V → V → ℝ :=
  fun a b c => ε a b c
    + B q a * (B lam b * B mu c + B mu b * B lam c)
    + B q b * (B lam a * B mu c + B mu a * B lam c)
    + B q c * (B lam a * B mu b + B mu a * B lam b)

theorem soft3_shift (B : LinearMap.BilinForm ℝ V) (hB : ∀ a b, B a b = B b a)
    (s g : ι → ℝ) (p : ι → V) (q : V) (hq : ∀ n, B (p n) q ≠ 0)
    (ε : V → V → V → ℝ) (lam mu : V) :
    soft3 B s g p q (shift3 B q lam mu ε)
      = soft3 B s g p q ε + 6 * ∑ n, s n * g n * (B lam (p n) * B mu (p n)) := by
  simp only [soft3, shift3]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h := hq n
  rw [hB q (p n)]
  linear_combination (6 * s n * g n * B lam (p n) * B mu (p n)) * mul_inv_cancel₀ h

/-- The demand of relativity for a spin-3 carrier of momentum `q`. The shifts allowed are
those that keep the polarization transverse and traceless: `λ·q = 0`, `μ·q = 0`, `λ·μ = 0`. -/
def Invariant3 (B : LinearMap.BilinForm ℝ V) (s g : ι → ℝ) (p : ι → V) (q : V) : Prop :=
  ∀ (ε : V → V → V → ℝ) (lam mu : V), B lam q = 0 → B mu q = 0 → B lam mu = 0 →
    soft3 B s g p q (shift3 B q lam mu ε) = soft3 B s g p q ε

theorem invariant3_iff (B : LinearMap.BilinForm ℝ V) (hB : ∀ a b, B a b = B b a)
    (s g : ι → ℝ) (p : ι → V) (q : V) (hq : ∀ n, B (p n) q ≠ 0) :
    Invariant3 B s g p q ↔
      ∀ lam mu : V, B lam q = 0 → B mu q = 0 → B lam mu = 0 →
        ∑ n, s n * g n * (B lam (p n) * B mu (p n)) = 0 := by
  constructor
  · intro h lam mu h1 h2 h3
    have h4 := h (fun _ _ _ => 0) lam mu h1 h2 h3
    rw [soft3_shift B hB s g p q hq] at h4
    linarith
  · intro h ε lam mu h1 h2 h3
    rw [soft3_shift B hB s g p q hq, h lam mu h1 h2 h3, mul_zero, add_zero]

end Soft

/-! ### The same statements in real spacetime, for a real collision -/

/-- The product of two spacetime vectors `(t, x, y, z)`, with signs `(-, +, +, +)`. -/
def minkowski : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  LinearMap.mk₂ ℝ (fun a b => -(a 0 * b 0) + a 1 * b 1 + a 2 * b 2 + a 3 * b 3)
    (by intro a a' b; simp only [Pi.add_apply]; ring)
    (by intro c a b; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intro a b b'; simp only [Pi.add_apply]; ring)
    (by intro c a b; simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem minkowski_apply (a b : Fin 4 → ℝ) :
    minkowski a b = -(a 0 * b 0) + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 := rfl

theorem minkowski_vec (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    minkowski ![a0, a1, a2, a3] ![b0, b1, b2, b3] = -(a0 * b0) + a1 * b1 + a2 * b2 + a3 * b3 :=
  rfl

theorem minkowski_symm (a b : Fin 4 → ℝ) : minkowski a b = minkowski b a := by
  rw [minkowski_apply, minkowski_apply]; ring

theorem minkowski_nondegenerate (v : Fin 4 → ℝ) (h : ∀ lam, minkowski lam v = 0) : v = 0 := by
  have h0 := h ![1, 0, 0, 0]
  have h1 := h ![0, 1, 0, 0]
  have h2 := h ![0, 0, 1, 0]
  have h3 := h ![0, 0, 0, 1]
  rw [minkowski_apply] at h0 h1 h2 h3
  simp only [vec4_0, vec4_1, vec4_2, vec4_3] at h0 h1 h2 h3
  funext i
  revert i
  refine forall_fin4 ?_ ?_ ?_ ?_
  · show v 0 = 0
    linarith
  · show v 1 = 0
    linarith
  · show v 2 = 0
    linarith
  · show v 3 = 0
    linarith

/-- Particle `a` going in along the x axis with energy `E` and momentum `k`. -/
def pA (E k : ℝ) : Fin 4 → ℝ := ![E, k, 0, 0]
/-- Particle `b` going in the opposite way. -/
def pB (E k : ℝ) : Fin 4 → ℝ := ![E, -k, 0, 0]
/-- Particle `a` coming out, deflected by the angle `θ`. -/
def pA' (E k θ : ℝ) : Fin 4 → ℝ := ![E, k * Real.cos θ, k * Real.sin θ, 0]
/-- Particle `b` coming out, opposite to `a`. -/
def pB' (E k θ : ℝ) : Fin 4 → ℝ := ![E, -(k * Real.cos θ), -(k * Real.sin θ), 0]
/-- A low-energy massless carrier moving up the z axis. -/
def qUp : Fin 4 → ℝ := ![1, 0, 0, 1]
/-- A low-energy massless carrier moving down the z axis. -/
def qDown : Fin 4 → ℝ := ![1, 0, 0, -1]

theorem scattering_conserves (Ea Eb k θ : ℝ) :
    pA Ea k + pB Eb k = pA' Ea k θ + pB' Eb k θ := by
  funext i
  revert i
  refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp only [Pi.add_apply, pA, pB, pA', pB', vec4_0, vec4_1, vec4_2, vec4_3] <;> ring

theorem scattering_deflects (Ea k θ : ℝ) (hk : k ≠ 0) (hθ : Real.sin θ ≠ 0) :
    pA Ea k ≠ pA' Ea k θ := by
  intro h
  have h2 := congrFun h 2
  simp only [pA, pA', vec4_2] at h2
  exact mul_ne_zero hk hθ h2.symm

theorem q_independent : ∀ a b : ℝ, a • qUp + b • qDown = 0 → a = 0 ∧ b = 0 := by
  intro a b h
  have h0 := congrFun h 0
  have h3 := congrFun h 3
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, qUp, qDown, vec4_0, vec4_3,
    Pi.zero_apply] at h0 h3
  constructor <;> linarith

theorem mink_pA_qUp (E k : ℝ) : minkowski (pA E k) qUp = -E := by
  simp only [pA, qUp, minkowski_vec]; ring
theorem mink_pB_qUp (E k : ℝ) : minkowski (pB E k) qUp = -E := by
  simp only [pB, qUp, minkowski_vec]; ring
theorem mink_pA'_qUp (E k θ : ℝ) : minkowski (pA' E k θ) qUp = -E := by
  simp only [pA', qUp, minkowski_vec]; ring
theorem mink_pB'_qUp (E k θ : ℝ) : minkowski (pB' E k θ) qUp = -E := by
  simp only [pB', qUp, minkowski_vec]; ring
theorem mink_pA_qDown (E k : ℝ) : minkowski (pA E k) qDown = -E := by
  simp only [pA, qDown, minkowski_vec]; ring
theorem mink_pB_qDown (E k : ℝ) : minkowski (pB E k) qDown = -E := by
  simp only [pB, qDown, minkowski_vec]; ring
theorem mink_pA'_qDown (E k θ : ℝ) : minkowski (pA' E k θ) qDown = -E := by
  simp only [pA', qDown, minkowski_vec]; ring
theorem mink_pB'_qDown (E k θ : ℝ) : minkowski (pB' E k θ) qDown = -E := by
  simp only [pB', qDown, minkowski_vec]; ring

theorem hq_up (Ea Eb k θ : ℝ) (hEa : 0 < Ea) (hEb : 0 < Eb) :
    ∀ n, minkowski (![pA Ea k, pB Eb k, pA' Ea k θ, pB' Eb k θ] n) qUp ≠ 0 := by
  refine forall_fin4 ?_ ?_ ?_ ?_
  · show minkowski (pA Ea k) qUp ≠ 0
    rw [mink_pA_qUp]; exact neg_ne_zero.mpr hEa.ne'
  · show minkowski (pB Eb k) qUp ≠ 0
    rw [mink_pB_qUp]; exact neg_ne_zero.mpr hEb.ne'
  · show minkowski (pA' Ea k θ) qUp ≠ 0
    rw [mink_pA'_qUp]; exact neg_ne_zero.mpr hEa.ne'
  · show minkowski (pB' Eb k θ) qUp ≠ 0
    rw [mink_pB'_qUp]; exact neg_ne_zero.mpr hEb.ne'

theorem hq_down (Ea Eb k θ : ℝ) (hEa : 0 < Ea) (hEb : 0 < Eb) :
    ∀ n, minkowski (![pA Ea k, pB Eb k, pA' Ea k θ, pB' Eb k θ] n) qDown ≠ 0 := by
  refine forall_fin4 ?_ ?_ ?_ ?_
  · show minkowski (pA Ea k) qDown ≠ 0
    rw [mink_pA_qDown]; exact neg_ne_zero.mpr hEa.ne'
  · show minkowski (pB Eb k) qDown ≠ 0
    rw [mink_pB_qDown]; exact neg_ne_zero.mpr hEb.ne'
  · show minkowski (pA' Ea k θ) qDown ≠ 0
    rw [mink_pA'_qDown]; exact neg_ne_zero.mpr hEa.ne'
  · show minkowski (pB' Eb k θ) qDown ≠ 0
    rw [mink_pB'_qDown]; exact neg_ne_zero.mpr hEb.ne'

/-- **All things fall alike, in real spacetime.** Two kinds of particle with energies `Ea`,
`Eb` collide head on with momentum `k` and scatter through an angle `θ` that is not 0 or a
half turn. If a massless spin-2 carrier couples to them with strengths `ga` and `gb`, and the
answer is the same in every frame for carriers sent up and down the z axis, then
`ga = gb`. -/
theorem equivalence_principle_minkowski (Ea Eb k θ ga gb : ℝ) (hEa : 0 < Ea) (hEb : 0 < Eb)
    (hk : k ≠ 0) (hθ : Real.sin θ ≠ 0)
    (h : Invariant2 minkowski ![-1, -1, 1, 1] ![ga, gb, ga, gb]
      ![pA Ea k, pB Eb k, pA' Ea k θ, pB' Eb k θ] qUp)
    (h' : Invariant2 minkowski ![-1, -1, 1, 1] ![ga, gb, ga, gb]
      ![pA Ea k, pB Eb k, pA' Ea k θ, pB' Eb k θ] qDown) :
    ga = gb :=
  equivalence_principle minkowski minkowski_symm minkowski_nondegenerate ga gb
    (pA Ea k) (pB Eb k) (pA' Ea k θ) (pB' Eb k θ) qUp qDown
    (scattering_conserves Ea Eb k θ) (scattering_deflects Ea k θ hk hθ) q_independent
    (hq_up Ea Eb k θ hEa hEb) (hq_down Ea Eb k θ hEa hEb) h h'

theorem const_vec4 {α : Type*} (g : α) : (![g, g, g, g] : Fin 4 → α) = fun _ => g := by
  funext i
  revert i
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> rfl

/-- Momentum is conserved in the collision: what leaves minus what enters is zero. -/
theorem scattering_sum_zero (Ea Eb k θ : ℝ) :
    ∑ n, (![-1, -1, 1, 1] : Fin 4 → ℝ) n •
      (![pA Ea k, pB Eb k, pA' Ea k θ, pB' Eb k θ] : Fin 4 → Fin 4 → ℝ) n = 0 := by
  rw [Fin.sum_univ_four]
  simp only [vec4_0, vec4_1, vec4_2, vec4_3]
  have h := scattering_conserves Ea Eb k θ
  have h' : pB' Eb k θ = pA Ea k + pB Eb k - pA' Ea k θ := by rw [h]; abel
  rw [h']
  module

/-- **All things fall alike, exactly when.** For the collision above, a massless spin-2
carrier gives the same answer in every frame exactly when the two couplings are equal.
So the hypothesis of `equivalence_principle_minkowski` can be met, and only in one way. -/
theorem equivalence_principle_iff (Ea Eb k θ ga gb : ℝ) (hEa : 0 < Ea) (hEb : 0 < Eb)
    (hk : k ≠ 0) (hθ : Real.sin θ ≠ 0) :
    (Invariant2 minkowski ![-1, -1, 1, 1] ![ga, gb, ga, gb]
        ![pA Ea k, pB Eb k, pA' Ea k θ, pB' Eb k θ] qUp ∧
      Invariant2 minkowski ![-1, -1, 1, 1] ![ga, gb, ga, gb]
        ![pA Ea k, pB Eb k, pA' Ea k θ, pB' Eb k θ] qDown) ↔ ga = gb := by
  constructor
  · intro hh
    exact equivalence_principle_minkowski Ea Eb k θ ga gb hEa hEb hk hθ hh.1 hh.2
  · intro hg
    rw [hg, const_vec4 gb]
    exact ⟨universal_coupling_invariant minkowski minkowski_symm _ gb _ qUp
        (hq_up Ea Eb k θ hEa hEb) (scattering_sum_zero Ea Eb k θ),
      universal_coupling_invariant minkowski minkowski_symm _ gb _ qDown
        (hq_down Ea Eb k θ hEa hEb) (scattering_sum_zero Ea Eb k θ)⟩

/-- **All things fall alike, for any number of kinds.** Take kinds of particle labelled by
`i`, with couplings `g i` to a massless spin-2 carrier and energies `E i`. Suppose every two
kinds `i` and `j` can meet in the head-on collision above (momentum `k i j`, angle `θ i j`,
deflected). Then the carrier gives the same answer in every frame, for every such
collision, exactly when all the couplings are equal. The two-kind result
`equivalence_principle_iff` is applied to each pair. -/
theorem equivalence_principle_many {κ : Type*} (g E : κ → ℝ) (hE : ∀ i, 0 < E i)
    (k θ : κ → κ → ℝ) (hk : ∀ i j, k i j ≠ 0) (hθ : ∀ i j, Real.sin (θ i j) ≠ 0) :
    (∀ i j,
      Invariant2 minkowski ![-1, -1, 1, 1] ![g i, g j, g i, g j]
          ![pA (E i) (k i j), pB (E j) (k i j), pA' (E i) (k i j) (θ i j),
            pB' (E j) (k i j) (θ i j)] qUp ∧
        Invariant2 minkowski ![-1, -1, 1, 1] ![g i, g j, g i, g j]
          ![pA (E i) (k i j), pB (E j) (k i j), pA' (E i) (k i j) (θ i j),
            pB' (E j) (k i j) (θ i j)] qDown) ↔
      ∀ i j, g i = g j :=
  ⟨fun h i j => (equivalence_principle_iff _ _ _ _ _ _ (hE i) (hE j) (hk i j) (hθ i j)).mp
      (h i j),
    fun h i j => (equivalence_principle_iff _ _ _ _ _ _ (hE i) (hE j) (hk i j) (hθ i j)).mpr
      (h i j)⟩

/-- **No long-range force of spin 3.** For the same collision, a massless spin-3 carrier
whose effect is the same in every frame cannot couple to either particle. -/
theorem no_spin_three_force (Ea Eb k θ ga gb : ℝ) (hEa : 0 < Ea) (hEb : 0 < Eb)
    (hk : k ≠ 0) (hθ : Real.sin θ ≠ 0)
    (h : Invariant3 minkowski ![-1, -1, 1, 1] ![ga, gb, ga, gb]
      ![pA Ea k, pB Eb k, pA' Ea k θ, pB' Eb k θ] qUp) :
    ga = 0 ∧ gb = 0 := by
  have cond := (invariant3_iff minkowski minkowski_symm _ _ _ qUp
    (hq_up Ea Eb k θ hEa hEb)).mp h
  have c1 := cond ![0, 1, 1, 0] ![0, 1, -1, 0]
    (by simp only [qUp, minkowski_vec]; ring) (by simp only [qUp, minkowski_vec]; ring)
    (by simp only [minkowski_vec]; ring)
  have c2 := cond ![0, 0, 1, 0] ![1, 0, 0, 1]
    (by simp only [qUp, minkowski_vec]; ring) (by simp only [qUp, minkowski_vec]; ring)
    (by simp only [minkowski_vec]; ring)
  rw [Fin.sum_univ_four] at c1 c2
  simp only [vec4_0, vec4_1, vec4_2, vec4_3, pA, pB, pA', pB', minkowski_vec] at c1 c2
  have hs := Real.sin_sq_add_cos_sq θ
  have e1 : (ga + gb) * (k ^ 2 * Real.sin θ ^ 2) = 0 := by
    linear_combination (-1 / 2 : ℝ) * c1 + (1 / 2 : ℝ) * (ga + gb) * k ^ 2 * hs
  have e2 : (gb * Eb - ga * Ea) * (k * Real.sin θ) = 0 := by
    linear_combination c2
  have hks : k ^ 2 * Real.sin θ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hk) (pow_ne_zero 2 hθ)
  have f1 : ga + gb = 0 := (mul_eq_zero.mp e1).resolve_right hks
  have f2 : gb * Eb - ga * Ea = 0 := (mul_eq_zero.mp e2).resolve_right (mul_ne_zero hk hθ)
  have hgb : gb = -ga := by linarith
  rw [hgb] at f2
  have f3 : ga * (Ea + Eb) = 0 := by linarith
  have hga : ga = 0 := (mul_eq_zero.mp f3).resolve_right (by positivity)
  exact ⟨hga, by rw [hgb, hga, neg_zero]⟩

/-- **Spin 3, exactly when.** The demand of relativity is met only by the carrier that
couples to nothing. -/
theorem no_spin_three_force_iff (Ea Eb k θ ga gb : ℝ) (hEa : 0 < Ea) (hEb : 0 < Eb)
    (hk : k ≠ 0) (hθ : Real.sin θ ≠ 0) :
    Invariant3 minkowski ![-1, -1, 1, 1] ![ga, gb, ga, gb]
      ![pA Ea k, pB Eb k, pA' Ea k θ, pB' Eb k θ] qUp ↔ (ga = 0 ∧ gb = 0) := by
  constructor
  · exact no_spin_three_force Ea Eb k θ ga gb hEa hEb hk hθ
  · intro hg ε lam mu _ _ _
    rw [hg.1, hg.2]
    simp only [soft3, Fin.sum_univ_four, vec4_0, vec4_1, vec4_2, vec4_3]
    ring

/-! ## Part 2. The field equation is forced -/

/-- Signs of the metric of flat spacetime: `(-, +, +, +)`. -/
def sgn : Fin 4 → ℝ := ![-1, 1, 1, 1]

theorem sgn_0 : sgn 0 = -1 := rfl
theorem sgn_1 : sgn 1 = 1 := rfl
theorem sgn_2 : sgn 2 = 1 := rfl
theorem sgn_3 : sgn 3 = 1 := rfl

/-- The metric of flat spacetime as a table. -/
def eta (μ ν : Fin 4) : ℝ := if μ = ν then sgn μ else 0

theorem eta_of_ne {μ ν : Fin 4} (h : μ ≠ ν) : eta μ ν = 0 := ite_eq_right h
theorem eta_00 : eta 0 0 = -1 := by rw [eta, ite_eq_left rfl, sgn_0]
theorem eta_11 : eta 1 1 = 1 := by rw [eta, ite_eq_left rfl, sgn_1]
theorem eta_22 : eta 2 2 = 1 := by rw [eta, ite_eq_left rfl, sgn_2]
theorem eta_33 : eta 3 3 = 1 := by rw [eta, ite_eq_left rfl, sgn_3]
theorem eta_01 : eta 0 1 = 0 := eta_of_ne (by decide)
theorem eta_02 : eta 0 2 = 0 := eta_of_ne (by decide)
theorem eta_03 : eta 0 3 = 0 := eta_of_ne (by decide)
theorem eta_10 : eta 1 0 = 0 := eta_of_ne (by decide)
theorem eta_12 : eta 1 2 = 0 := eta_of_ne (by decide)
theorem eta_13 : eta 1 3 = 0 := eta_of_ne (by decide)
theorem eta_20 : eta 2 0 = 0 := eta_of_ne (by decide)
theorem eta_21 : eta 2 1 = 0 := eta_of_ne (by decide)
theorem eta_23 : eta 2 3 = 0 := eta_of_ne (by decide)
theorem eta_30 : eta 3 0 = 0 := eta_of_ne (by decide)
theorem eta_31 : eta 3 1 = 0 := eta_of_ne (by decide)
theorem eta_32 : eta 3 2 = 0 := eta_of_ne (by decide)

/-- `k·k`: the wave vector multiplied with itself. -/
def ksq (k : Fin 4 → ℝ) : ℝ := ∑ i, sgn i * k i * k i
/-- `k·A` for two vectors. -/
def kdot (k A : Fin 4 → ℝ) : ℝ := ∑ i, sgn i * k i * A i
/-- `k` contracted with one slot of the field `h`. -/
def contract (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (ν : Fin 4) : ℝ := ∑ i, sgn i * k i * h i ν
/-- `k` contracted with both slots of `h`. -/
def contract2 (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ i, ∑ j, sgn i * sgn j * k i * k j * h i j
/-- The trace of `h`. -/
def tr (h : Fin 4 → Fin 4 → ℝ) : ℝ := ∑ i, sgn i * h i i

/-! ### Spin 1: Maxwell -/

/-- The most general field equation for a vector field `A` with two derivatives:
`a (k·k) A_μ + b k_μ (k·A)`, written for one wave with wave vector `k`. -/
def candidate1 (a b : ℝ) (k A : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  a * (ksq k * A μ) + b * (k μ * kdot k A)

theorem divergence_candidate1 (a b : ℝ) (k A : Fin 4 → ℝ) :
    ∑ μ, sgn μ * k μ * candidate1 a b k A μ = (a + b) * (ksq k * kdot k A) := by
  simp only [candidate1, ksq, kdot, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3]
  ring

/-- **Maxwell's equations are forced.** A source that is conserved can be attached to the
field only if `b = -a`. That choice is Maxwell's. -/
theorem maxwell_unique (a b : ℝ) :
    (∀ k A : Fin 4 → ℝ, ∑ μ, sgn μ * k μ * candidate1 a b k A μ = 0) ↔ b = -a := by
  constructor
  · intro H
    have t := H ![0, 1, 0, 0] ![0, 1, 0, 0]
    rw [divergence_candidate1] at t
    simp only [ksq, kdot, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3, vec4_0, vec4_1,
      vec4_2, vec4_3] at t
    linarith
  · rintro rfl k A
    rw [divergence_candidate1]; ring

/-- The same condition makes the equation blind to the change `A → A + ξ k`, which is
what leaves a massless spin-1 particle with two states. -/
theorem maxwell_gauge (a b : ℝ) :
    (∀ (k : Fin 4 → ℝ) (ξ : ℝ) (μ : Fin 4), candidate1 a b k (fun ν => ξ * k ν) μ = 0) ↔
      b = -a := by
  have key : ∀ (k : Fin 4 → ℝ) (ξ : ℝ) (μ : Fin 4),
      candidate1 a b k (fun ν => ξ * k ν) μ = (a + b) * (ξ * ksq k * k μ) := by
    intro k ξ μ
    simp only [candidate1, ksq, kdot, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3]
    ring
  constructor
  · intro H
    have t := H ![0, 1, 0, 0] 1 1
    rw [key] at t
    simp only [ksq, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3, vec4_0, vec4_1, vec4_2,
      vec4_3] at t
    linarith
  · rintro rfl k ξ μ
    rw [key]; ring

/-- With `b = -a` the equation is the divergence of the field strength
`F_{μν} = k_μ A_ν - k_ν A_μ`, as in Maxwell's theory. -/
theorem maxwell_field_strength (k A : Fin 4 → ℝ) (μ : Fin 4) :
    ∑ ν, sgn ν * k ν * (k ν * A μ - k μ * A ν) = candidate1 1 (-1) k A μ := by
  simp only [candidate1, ksq, kdot, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3]
  ring

/-! ### Spin 2: linearized Einstein -/

/-- The most general field equation for a symmetric field `h` with two derivatives, built
from `h`, the wave vector `k` and the metric. Five terms, five unknown numbers. -/
def candidate (a b c d e : ℝ) (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  a * (ksq k * h μ ν) + b * (k μ * contract k h ν + k ν * contract k h μ)
    + c * (k μ * k ν * tr h) + d * (eta μ ν * ksq k * tr h) + e * (eta μ ν * contract2 k h)

/-- The divergence of a two-index object. -/
def divergence (k : Fin 4 → ℝ) (K : Fin 4 → Fin 4 → ℝ) (ν : Fin 4) : ℝ :=
  ∑ μ, sgn μ * k μ * K μ ν

/-- The change of `h` that a change of coordinates makes: `k_μ ξ_ν + k_ν ξ_μ`. -/
def pureGauge (k ξ : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ := k μ * ξ ν + k ν * ξ μ

theorem divergence_candidate_sym (a b c d e : ℝ) (k : Fin 4 → ℝ) (g : Fin 4 → Fin 4 → ℝ) :
    ∀ ν, divergence k (candidate a b c d e k (fun μ ν => (g μ ν + g ν μ) / 2)) ν
      = (a + b) * (ksq k * contract k (fun μ ν => (g μ ν + g ν μ) / 2) ν)
        + (b + e) * (k ν * contract2 k (fun μ ν => (g μ ν + g ν μ) / 2))
        + (c + d) * (ksq k * k ν * tr (fun μ ν => (g μ ν + g ν μ) / 2)) := by
  refine forall_fin4 ?_ ?_ ?_ ?_ <;>
  · simp only [divergence, candidate, ksq, contract, contract2, tr, Fin.sum_univ_four,
      sgn_0, sgn_1, sgn_2, sgn_3, eta_00, eta_11, eta_22, eta_33, eta_01, eta_02, eta_03,
      eta_10, eta_12, eta_13, eta_20, eta_21, eta_23, eta_30, eta_31, eta_32]
    ring

theorem symmetrize (h : Fin 4 → Fin 4 → ℝ) (hsym : ∀ μ ν, h μ ν = h ν μ) :
    (fun μ ν => (h μ ν + h ν μ) / 2) = h := by
  funext μ ν
  rw [hsym ν μ]; ring

/-- The divergence of the candidate equation, for a symmetric field. -/
theorem divergence_candidate (a b c d e : ℝ) (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ)
    (hsym : ∀ μ ν, h μ ν = h ν μ) (ν : Fin 4) :
    divergence k (candidate a b c d e k h) ν
      = (a + b) * (ksq k * contract k h ν) + (b + e) * (k ν * contract2 k h)
        + (c + d) * (ksq k * k ν * tr h) := by
  have key := divergence_candidate_sym a b c d e k h ν
  rw [symmetrize h hsym] at key
  exact key

/-- Test fields used to read off the coefficients. -/
def tK : Fin 4 → ℝ := ![0, 1, 0, 0]
def tH12 : Fin 4 → Fin 4 → ℝ := ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 0]]
def tH22 : Fin 4 → Fin 4 → ℝ := ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0]]
def tH11 : Fin 4 → Fin 4 → ℝ := ![![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]

theorem tH12_symm : ∀ μ ν, tH12 μ ν = tH12 ν μ := by
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> rfl
theorem tH22_symm : ∀ μ ν, tH22 μ ν = tH22 ν μ := by
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> rfl
theorem tH11_symm : ∀ μ ν, tH11 μ ν = tH11 ν μ := by
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> rfl

/-- **Conservation.** The candidate equation can be attached to a conserved source of
energy and momentum exactly when `b = -a`, `e = a` and `d = -c`. -/
theorem conserved_iff (a b c d e : ℝ) :
    (∀ (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ), (∀ μ ν, h μ ν = h ν μ) →
        ∀ ν, divergence k (candidate a b c d e k h) ν = 0) ↔
      (b = -a ∧ e = a ∧ d = -c) := by
  constructor
  · intro H
    have t1 := H tK tH12 tH12_symm 2
    have t2 := H tK tH22 tH22_symm 1
    have t3 := H tK tH11 tH11_symm 1
    rw [divergence_candidate _ _ _ _ _ _ _ tH12_symm] at t1
    rw [divergence_candidate _ _ _ _ _ _ _ tH22_symm] at t2
    rw [divergence_candidate _ _ _ _ _ _ _ tH11_symm] at t3
    simp only [ksq, contract, contract2, tr, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3,
      tK, tH12, tH22, tH11, vec4_0, vec4_1, vec4_2, vec4_3] at t1 t2 t3
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩ k h hsym ν
    rw [divergence_candidate a b c d e k h hsym ν, h1, h2, h3]
    ring

/-- The candidate equation applied to a pure change of coordinates. -/
theorem candidate_pureGauge (a b c d e : ℝ) (k ξ : Fin 4 → ℝ) :
    ∀ μ ν, candidate a b c d e k (pureGauge k ξ) μ ν
      = (a + b) * (ksq k * (k μ * ξ ν + k ν * ξ μ)) + 2 * (b + c) * (k μ * k ν * kdot k ξ)
        + 2 * (d + e) * (eta μ ν * ksq k * kdot k ξ) := by
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
  · simp only [candidate, pureGauge, ksq, kdot, contract, contract2, tr, Fin.sum_univ_four,
      sgn_0, sgn_1, sgn_2, sgn_3, eta_00, eta_11, eta_22, eta_33, eta_01, eta_02, eta_03,
      eta_10, eta_12, eta_13, eta_20, eta_21, eta_23, eta_30, eta_31, eta_32]
    ring

/-- **Gauge invariance.** The candidate equation ignores changes of coordinates exactly
when `b = -a`, `c = a` and `e = -d`. This is what leaves a massless spin-2 particle with
two states. -/
theorem gauge_invariant_iff (a b c d e : ℝ) :
    (∀ (k ξ : Fin 4 → ℝ) (μ ν : Fin 4), candidate a b c d e k (pureGauge k ξ) μ ν = 0) ↔
      (b = -a ∧ c = a ∧ e = -d) := by
  constructor
  · intro H
    have t1 := H tK ![0, 0, 1, 0] 1 2
    have t2 := H tK ![0, 1, 0, 0] 2 2
    have t3 := H tK ![0, 1, 0, 0] 1 1
    rw [candidate_pureGauge] at t1 t2 t3
    simp only [ksq, kdot, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3, tK, vec4_0, vec4_1,
      vec4_2, vec4_3, eta_11, eta_22, eta_12] at t1 t2 t3
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩ k ξ μ ν
    rw [candidate_pureGauge, h1, h2, h3]
    ring

/-- **The spin-2 field equation is unique.** Conservation and gauge invariance together
leave one equation, up to an overall factor `a`. -/
theorem spin_two_equation_unique (a b c d e : ℝ) :
    ((∀ (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ), (∀ μ ν, h μ ν = h ν μ) →
        ∀ ν, divergence k (candidate a b c d e k h) ν = 0) ∧
      (∀ (k ξ : Fin 4 → ℝ) (μ ν : Fin 4), candidate a b c d e k (pureGauge k ξ) μ ν = 0)) ↔
      (b = -a ∧ c = a ∧ d = -a ∧ e = a) := by
  rw [conserved_iff, gauge_invariant_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, ⟨_, h5, _⟩⟩
    exact ⟨h1, h5, by linarith, h2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h4, by linarith⟩, ⟨h1, h2, by linarith⟩⟩

/-- **Conservation alone is not enough.** The equation with `a = 1`, `b = -1`, `c = 0`,
`d = 0`, `e = 1` can be attached to a conserved source, but it does not ignore changes of
coordinates. So conservation leaves two free numbers (`conserved_iff`), and it is the
demand of gauge invariance, which a massless spin-2 field needs to keep two states, that
fixes the second one. -/
theorem conserved_not_gauge_invariant :
    (∀ (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ), (∀ μ ν, h μ ν = h ν μ) →
        ∀ ν, divergence k (candidate 1 (-1) 0 0 1 k h) ν = 0) ∧
      ¬ (∀ (k ξ : Fin 4 → ℝ) (μ ν : Fin 4), candidate 1 (-1) 0 0 1 k (pureGauge k ξ) μ ν = 0) :=
  ⟨(conserved_iff 1 (-1) 0 0 1).mpr ⟨rfl, rfl, by norm_num⟩,
    fun h => by
      have h2 := ((gauge_invariant_iff 1 (-1) 0 0 1).mp h).2.1
      norm_num at h2⟩

/-! ### That one equation is Einstein's, to first order -/

/-- The curvature (Riemann tensor) of the metric `flat + h`, to first order in `h`, for one
wave with wave vector `k`. -/
def riemann (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (μ ν ρ σ : Fin 4) : ℝ :=
  -(1 / 2) * (k ν * k ρ * h μ σ + k μ * k σ * h ν ρ - k μ * k ρ * h ν σ - k ν * k σ * h μ ρ)

/-- The Ricci tensor: the curvature with two slots contracted. -/
def ricci (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (ν σ : Fin 4) : ℝ :=
  ∑ μ, sgn μ * riemann k h μ ν μ σ

/-- The curvature scalar. -/
def scalar (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) : ℝ := ∑ ν, sgn ν * ricci k h ν ν

/-- The Einstein tensor to first order: Ricci minus half the metric times the scalar. -/
def einstein (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  ricci k h μ ν - 1 / 2 * (eta μ ν * scalar k h)

theorem einstein_eq_candidate_sym (k : Fin 4 → ℝ) (g : Fin 4 → Fin 4 → ℝ) :
    ∀ μ ν, einstein k (fun μ ν => (g μ ν + g ν μ) / 2) μ ν
      = 1 / 2 * candidate 1 (-1) 1 (-1) 1 k (fun μ ν => (g μ ν + g ν μ) / 2) μ ν := by
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
  · simp only [einstein, ricci, scalar, riemann, candidate, ksq, contract, contract2, tr,
      Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3, eta_00, eta_11, eta_22, eta_33, eta_01,
      eta_02, eta_03, eta_10, eta_12, eta_13, eta_20, eta_21, eta_23, eta_30, eta_31, eta_32]
    ring

/-- The unique equation is the Einstein tensor to first order. -/
theorem einstein_eq_candidate (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ)
    (hsym : ∀ μ ν, h μ ν = h ν μ) (μ ν : Fin 4) :
    einstein k h μ ν = 1 / 2 * candidate 1 (-1) 1 (-1) 1 k h μ ν := by
  have key := einstein_eq_candidate_sym k h μ ν
  rw [symmetrize h hsym] at key
  exact key

/-- **Only Einstein.** Any second-order equation for a symmetric field that can be attached
to a conserved source and ignores changes of coordinates is a multiple of Einstein's
equation, to first order in the field. -/
theorem only_einstein (a b c d e : ℝ)
    (hcons : ∀ (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ), (∀ μ ν, h μ ν = h ν μ) →
      ∀ ν, divergence k (candidate a b c d e k h) ν = 0)
    (hgauge : ∀ (k ξ : Fin 4 → ℝ) (μ ν : Fin 4), candidate a b c d e k (pureGauge k ξ) μ ν = 0)
    (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (hsym : ∀ μ ν, h μ ν = h ν μ) (μ ν : Fin 4) :
    candidate a b c d e k h μ ν = 2 * a * einstein k h μ ν := by
  obtain ⟨h1, h2, h3, h4⟩ := (spin_two_equation_unique a b c d e).mp ⟨hcons, hgauge⟩
  rw [einstein_eq_candidate k h hsym, h1, h2, h3, h4]
  simp only [candidate]
  ring

/-- And Einstein's first-order equation does pass both tests, so the list is not empty. -/
theorem einstein_passes :
    (∀ (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ), (∀ μ ν, h μ ν = h ν μ) →
        ∀ ν, divergence k (candidate 1 (-1) 1 (-1) 1 k h) ν = 0) ∧
      (∀ (k ξ : Fin 4 → ℝ) (μ ν : Fin 4),
        candidate 1 (-1) 1 (-1) 1 k (pureGauge k ξ) μ ν = 0) :=
  (spin_two_equation_unique 1 (-1) 1 (-1) 1).mpr ⟨rfl, rfl, rfl, rfl⟩

/-! ## Part 3. The range of a force -/

/-- The static field of a point source when the carrier has mass `m`: `exp(-μ r) / r`
with `μ = m c / ħ`. For `μ = 0` it is the `1 / r` of Newton and Coulomb. -/
def yukawa (μ r : ℝ) : ℝ := Real.exp (-(μ * r)) / r

theorem yukawa_massless (r : ℝ) : yukawa 0 r = 1 / r := by
  simp only [yukawa, zero_mul, neg_zero, Real.exp_zero]

/-- First derivative of the field. -/
theorem yukawa_deriv (μ r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (yukawa μ) (-(μ * r + 1) * Real.exp (-(μ * r)) / (r * r)) r := by
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (-(μ * x)))
      (Real.exp (-(μ * r)) * (-(μ * 1))) r :=
    (((hasDerivAt_id r).const_mul μ).neg).exp
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(μ * x)) / x)
      ((Real.exp (-(μ * r)) * (-(μ * 1)) * r - Real.exp (-(μ * r)) * 1) / r ^ 2) r :=
    h1.div (hasDerivAt_id r) hr
  have h3 : (Real.exp (-(μ * r)) * (-(μ * 1)) * r - Real.exp (-(μ * r)) * 1) / r ^ 2
      = -(μ * r + 1) * Real.exp (-(μ * r)) / (r * r) := by ring
  rw [h3] at h2
  exact h2

/-- Second derivative of the field. -/
theorem yukawa_deriv2 (μ r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => -(μ * x + 1) * Real.exp (-(μ * x)) / (x * x))
      ((μ ^ 2 * (r * r) + 2 * μ * r + 2) * Real.exp (-(μ * r)) / (r * r * r)) r := by
  have hE : HasDerivAt (fun x : ℝ => Real.exp (-(μ * x)))
      (Real.exp (-(μ * r)) * (-(μ * 1))) r :=
    (((hasDerivAt_id r).const_mul μ).neg).exp
  have hL : HasDerivAt (fun x : ℝ => -(μ * x + 1)) (-(μ * 1)) r :=
    (((hasDerivAt_id r).const_mul μ).add_const 1).neg
  have hN : HasDerivAt (fun x : ℝ => -(μ * x + 1) * Real.exp (-(μ * x)))
      (-(μ * 1) * Real.exp (-(μ * r)) + -(μ * r + 1) * (Real.exp (-(μ * r)) * (-(μ * 1)))) r :=
    hL.mul hE
  have hD : HasDerivAt (fun x : ℝ => x * x) (1 * r + r * 1) r :=
    (hasDerivAt_id r).mul (hasDerivAt_id r)
  have hx : r * r ≠ 0 := mul_ne_zero hr hr
  have h2 : HasDerivAt (fun x : ℝ => -(μ * x + 1) * Real.exp (-(μ * x)) / (x * x))
      (((-(μ * 1) * Real.exp (-(μ * r)) + -(μ * r + 1) * (Real.exp (-(μ * r)) * (-(μ * 1))))
        * (r * r) - -(μ * r + 1) * Real.exp (-(μ * r)) * (1 * r + r * 1)) / (r * r) ^ 2) r :=
    hN.div hD hx
  have h3 : ((-(μ * 1) * Real.exp (-(μ * r)) + -(μ * r + 1) * (Real.exp (-(μ * r)) * (-(μ * 1))))
        * (r * r) - -(μ * r + 1) * Real.exp (-(μ * r)) * (1 * r + r * 1)) / (r * r) ^ 2
      = (μ ^ 2 * (r * r) + 2 * μ * r + 2) * Real.exp (-(μ * r)) / (r * r * r) := by
    rw [div_eq_div_iff (pow_ne_zero 2 hx) (mul_ne_zero hx hr)]
    ring
  rw [h3] at h2
  exact h2

/-- **The field equation with a mass.** Away from the source the field obeys
`φ'' + (2 / r) φ' = μ² φ`, the static wave equation for a carrier of mass `m = ħ μ / c`.
With `μ = 0` this is the equation behind the inverse-square law. -/
theorem yukawa_solves (μ r : ℝ) (hr : r ≠ 0) :
    (μ ^ 2 * (r * r) + 2 * μ * r + 2) * Real.exp (-(μ * r)) / (r * r * r)
      + 2 / r * (-(μ * r + 1) * Real.exp (-(μ * r)) / (r * r)) = μ ^ 2 * yukawa μ r := by
  simp only [yukawa]
  linear_combination (μ ^ 2 * Real.exp (-(μ * r)) * r⁻¹ * (r * r⁻¹ + 1)) * mul_inv_cancel₀ hr

/-- **The range.** Each extra distance `1 / μ = ħ / (m c)` cuts the field, beyond the usual
`1 / r`, by the factor `e`. A massless carrier (`μ = 0`) has unlimited range. -/
theorem yukawa_range (μ r : ℝ) (hμ : μ ≠ 0) (hr : r ≠ 0) (hr' : r + 1 / μ ≠ 0) :
    yukawa μ (r + 1 / μ) * (r + 1 / μ) = Real.exp (-1) * (yukawa μ r * r) := by
  have e1 : ∀ x : ℝ, x ≠ 0 → yukawa μ x * x = Real.exp (-(μ * x)) := by
    intro x hx
    rw [yukawa, div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hx, mul_one]
  rw [e1 _ hr', e1 _ hr, ← Real.exp_add]
  congr 1
  rw [mul_add, mul_one_div_cancel hμ]
  ring

/-! ### The radial equation, with derivatives, and which solution is the force

`yukawa_solves` checks an identity between the closed forms of the derivatives. The results
below state the same with `HasDerivAt`, find every solution of the radial equation, and show
that asking the field to die away far from the source picks the Yukawa solution. The
equation itself, `φ'' + (2 / r) φ' = μ² φ` with `μ = m c / ħ`, is an input: it is the static
form of the field equation of a free carrier of mass `m` (the Klein-Gordon equation) for a
field that depends only on the distance `r`. That step is not proved here. -/

/-- The first derivative of the Yukawa field, as a function. -/
def yukawa' (μ r : ℝ) : ℝ := -(μ * r + 1) * Real.exp (-(μ * r)) / (r * r)

/-- The second derivative of the Yukawa field, as a function. -/
def yukawa'' (μ r : ℝ) : ℝ := (μ ^ 2 * (r * r) + 2 * μ * r + 2) * Real.exp (-(μ * r)) / (r * r * r)

/-- **The Yukawa field solves the radial equation, with real derivatives.** Away from the
source, `yukawa'` is the derivative of `yukawa`, `yukawa''` is the derivative of `yukawa'`,
and together they obey `φ'' + (2 / r) φ' = μ² φ`. -/
theorem yukawa_radial (μ r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (yukawa μ) (yukawa' μ r) r ∧ HasDerivAt (yukawa' μ) (yukawa'' μ r) r ∧
      yukawa'' μ r + 2 / r * yukawa' μ r = μ ^ 2 * yukawa μ r :=
  ⟨yukawa_deriv μ r hr, yukawa_deriv2 μ r hr, yukawa_solves μ r hr⟩

/-- A function whose derivative is zero at every positive `r` takes one value on `r > 0`. -/
theorem const_on_pos {F : ℝ → ℝ} (hF : ∀ r, 0 < r → HasDerivAt F 0 r) {r : ℝ} (hr : 0 < r) :
    F r = F 1 :=
  (isOpen_Ioi (a := (0 : ℝ))).is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun x hx => (hF x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hF x hx).deriv) hr (show (0 : ℝ) < 1 from one_pos)

/-- **Every solution of the radial equation.** For `μ > 0`, a field `φ` with derivative `φ'`
and second derivative `φ''` on `r > 0` that obeys `φ'' + (2 / r) φ' = μ² φ` there is a mix of
two solutions: the Yukawa field `e^{-μ r} / r`, which dies away, and `e^{μ r} / r`, which
grows without bound. -/
theorem radial_solutions {μ : ℝ} (hμ : 0 < μ) (φ φ' φ'' : ℝ → ℝ)
    (h1 : ∀ r, 0 < r → HasDerivAt φ (φ' r) r) (h2 : ∀ r, 0 < r → HasDerivAt φ' (φ'' r) r)
    (heq : ∀ r, 0 < r → φ'' r + 2 / r * φ' r = μ ^ 2 * φ r) :
    ∃ A B : ℝ, ∀ r, 0 < r → φ r = A * yukawa μ r + B * (Real.exp (μ * r) / r) := by
  -- `u = r φ` obeys `u'' = μ² u`, and `w = u' + μ u` obeys `w' = μ w`.
  have hμ0 : μ ≠ 0 := hμ.ne'
  have hw' : ∀ r, 0 < r → HasDerivAt (fun x => φ x + x * φ' x + μ * (x * φ x))
      (μ * (φ r + r * φ' r + μ * (r * φ r))) r := by
    intro r hr
    have hu : HasDerivAt (fun x => x * φ x) (1 * φ r + r * φ' r) r :=
      (hasDerivAt_id r).mul (h1 r hr)
    have hv : HasDerivAt (fun x => x * φ' x) (1 * φ' r + r * φ'' r) r :=
      (hasDerivAt_id r).mul (h2 r hr)
    have e2 : r * φ'' r + 2 * φ' r = μ ^ 2 * (r * φ r) := by
      have e := heq r hr
      have hr0 : r ≠ 0 := hr.ne'
      have e3 : r * φ'' r + 2 * φ' r = r * (φ'' r + 2 / r * φ' r) := by
        rw [mul_add, ← mul_assoc, show r * (2 / r) = 2 by field_simp]
      rw [e3, e]
      ring
    refine (((h1 r hr).add hv).add (hu.const_mul μ)).congr_deriv ?_
    linear_combination e2
  -- `w e^{-μ r}` is constant.
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ r, 0 < r →
      (φ r + r * φ' r + μ * (r * φ r)) * Real.exp (-(μ * r)) = C := by
    refine ⟨_, fun r hr => const_on_pos
      (F := fun x => (φ x + x * φ' x + μ * (x * φ x)) * Real.exp (-(μ * x)))
      (fun x hx => ?_) hr⟩
    have hE : HasDerivAt (fun y : ℝ => Real.exp (-(μ * y)))
        (Real.exp (-(μ * x)) * (-(μ * 1))) x :=
      (((hasDerivAt_id x).const_mul μ).neg).exp
    refine ((hw' x hx).mul hE).congr_deriv ?_
    ring
  have hwC : ∀ r, 0 < r → φ r + r * φ' r + μ * (r * φ r) = C * Real.exp (μ * r) := by
    intro r hr
    rw [← hC r hr, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  -- `u e^{μ r} - C e^{2 μ r} / (2 μ)` is constant.
  have hc : C / (2 * μ) * (2 * μ) = C := by field_simp
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ r, 0 < r →
      r * φ r * Real.exp (μ * r) - C / (2 * μ) * Real.exp (μ * r) ^ 2 = D := by
    refine ⟨_, fun r hr => const_on_pos
      (F := fun x => x * φ x * Real.exp (μ * x) - C / (2 * μ) * Real.exp (μ * x) ^ 2)
      (fun x hx => ?_) hr⟩
    have hE : HasDerivAt (fun y : ℝ => Real.exp (μ * y)) (Real.exp (μ * x) * (μ * 1)) x :=
      ((hasDerivAt_id x).const_mul μ).exp
    have hE2 : HasDerivAt (fun y : ℝ => Real.exp (μ * y) ^ 2)
        (2 * Real.exp (μ * x) * (Real.exp (μ * x) * (μ * 1))) x :=
      (hE.pow 2).congr_deriv (by norm_num)
    have hu : HasDerivAt (fun y => y * φ y) (1 * φ x + x * φ' x) x :=
      (hasDerivAt_id x).mul (h1 x hx)
    refine ((hu.mul hE).sub (hE2.const_mul (C / (2 * μ)))).congr_deriv ?_
    have e := hwC x hx
    linear_combination Real.exp (μ * x) * e - Real.exp (μ * x) ^ 2 * hc
  refine ⟨D, C / (2 * μ), fun r hr => ?_⟩
  have hr0 : r ≠ 0 := hr.ne'
  have hpos : Real.exp (μ * r) ≠ 0 := (Real.exp_pos _).ne'
  rw [yukawa, Real.exp_neg, ← hD r hr]
  field_simp
  ring

/-- `r e^{-μ r}` dies away as `r` grows, for `μ > 0`. -/
theorem tendsto_mul_exp_neg {μ : ℝ} (hμ : 0 < μ) :
    Filter.Tendsto (fun r => r * Real.exp (-(μ * r))) Filter.atTop (nhds 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (Filter.Tendsto.const_mul_atTop hμ Filter.tendsto_id)
  have h2 := h.const_mul (1 / μ)
  rw [mul_zero] at h2
  refine h2.congr fun r => ?_
  simp only [Function.comp_apply, id, pow_one]
  field_simp

/-- `e^{-μ r}` dies away as `r` grows, for `μ > 0`. -/
theorem tendsto_exp_neg_mul {μ : ℝ} (hμ : 0 < μ) :
    Filter.Tendsto (fun r => Real.exp (-(μ * r))) Filter.atTop (nhds 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Filter.Tendsto.const_mul_atTop hμ Filter.tendsto_id)

/-- **The Yukawa field dies away far from the source.** So it meets the hypothesis of
`decaying_radial_solution`. -/
theorem yukawa_tendsto_zero {μ : ℝ} (hμ : 0 < μ) :
    Filter.Tendsto (yukawa μ) Filter.atTop (nhds 0) := by
  have h := (tendsto_exp_neg_mul hμ).mul tendsto_inv_atTop_zero
  rw [mul_zero] at h
  refine h.congr fun r => ?_
  rw [yukawa, div_eq_mul_inv]

/-- **The force of a carrier with mass is the Yukawa field.** For `μ > 0`, a solution of
the radial equation on `r > 0` that dies away far from the source is a multiple of
`e^{-μ r} / r`. The growing solution is ruled out by the demand that the field vanish far
away, which is a choice of boundary condition, not a consequence of the equation. -/
theorem decaying_radial_solution {μ : ℝ} (hμ : 0 < μ) (φ φ' φ'' : ℝ → ℝ)
    (h1 : ∀ r, 0 < r → HasDerivAt φ (φ' r) r) (h2 : ∀ r, 0 < r → HasDerivAt φ' (φ'' r) r)
    (heq : ∀ r, 0 < r → φ'' r + 2 / r * φ' r = μ ^ 2 * φ r)
    (hdecay : Filter.Tendsto φ Filter.atTop (nhds 0)) :
    ∃ A : ℝ, ∀ r, 0 < r → φ r = A * yukawa μ r := by
  obtain ⟨A, B, hAB⟩ := radial_solutions hμ φ φ' φ'' h1 h2 heq
  -- `φ r · r e^{-μ r} = A e^{-2 μ r} + B` tends both to `0` and to `B`.
  have hlim0 : Filter.Tendsto (fun r => φ r * (r * Real.exp (-(μ * r)))) Filter.atTop
      (nhds 0) := by
    have h := hdecay.mul (tendsto_mul_exp_neg hμ)
    rwa [mul_zero] at h
  have hlimB : Filter.Tendsto (fun r => φ r * (r * Real.exp (-(μ * r)))) Filter.atTop
      (nhds B) := by
    have h := (((tendsto_exp_neg_mul hμ).pow 2).const_mul A).add_const B
    rw [zero_pow two_ne_zero, mul_zero, zero_add] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with r hr
    rw [hAB r hr, yukawa]
    have hexp : Real.exp (-(μ * r)) = (Real.exp (μ * r))⁻¹ := Real.exp_neg _
    have hpos : 0 < Real.exp (μ * r) := Real.exp_pos _
    rw [hexp]
    field_simp
  have hB : B = 0 := tendsto_nhds_unique hlimB hlim0
  refine ⟨A, fun r hr => ?_⟩
  rw [hAB r hr, hB, zero_mul, add_zero]

/-- The hypotheses of `decaying_radial_solution` can be met: the Yukawa field meets them. -/
theorem yukawa_meets_radial {μ : ℝ} (hμ : 0 < μ) :
    (∀ r, 0 < r → HasDerivAt (yukawa μ) (yukawa' μ r) r) ∧
      (∀ r, 0 < r → HasDerivAt (yukawa' μ) (yukawa'' μ r) r) ∧
      (∀ r, 0 < r → yukawa'' μ r + 2 / r * yukawa' μ r = μ ^ 2 * yukawa μ r) ∧
      Filter.Tendsto (yukawa μ) Filter.atTop (nhds 0) :=
  ⟨fun r hr => (yukawa_radial μ r hr.ne').1, fun r hr => (yukawa_radial μ r hr.ne').2.1,
    fun r hr => (yukawa_radial μ r hr.ne').2.2, yukawa_tendsto_zero hμ⟩

/-! ## Part 4. Waves, and what each spin can couple to

These are claims that Step 9 makes in passing. They need no outside input, so they are
proved here outright. -/

/-- `k·k` written out: minus the square of the frequency plus the square of the wave
number, in units where the top speed is 1. -/
theorem ksq_eq (k : Fin 4 → ℝ) :
    ksq k = -(k 0 * k 0) + k 1 * k 1 + k 2 * k 2 + k 3 * k 3 := by
  simp only [ksq, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3]
  ring

/-- `k·k = 0` says the wave moves at the top speed: its frequency equals its wave number. -/
theorem ksq_eq_zero_iff (k : Fin 4 → ℝ) :
    ksq k = 0 ↔ k 0 * k 0 = k 1 * k 1 + k 2 * k 2 + k 3 * k 3 := by
  rw [ksq_eq]
  constructor <;> intro h <;> linarith

/-! ### Gravity's ripples and light share one speed -/

theorem ricci_eq_sym (k : Fin 4 → ℝ) (g : Fin 4 → Fin 4 → ℝ) :
    ∀ ν σ, ricci k (fun μ ν => (g μ ν + g ν μ) / 2) ν σ
      = -(1 / 2) * (k ν * contract k (fun μ ν => (g μ ν + g ν μ) / 2) σ
          + k σ * contract k (fun μ ν => (g μ ν + g ν μ) / 2) ν
          - ksq k * ((g ν σ + g σ ν) / 2)
          - k ν * k σ * tr (fun μ ν => (g μ ν + g ν μ) / 2)) := by
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
  · simp only [ricci, riemann, ksq, contract, tr, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2,
      sgn_3]
    ring

/-- The Ricci tensor of a ripple, written out, for a symmetric field. -/
theorem ricci_eq (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) (hsym : ∀ μ ν, h μ ν = h ν μ)
    (ν σ : Fin 4) :
    ricci k h ν σ = -(1 / 2) * (k ν * contract k h σ + k σ * contract k h ν
      - ksq k * h ν σ - k ν * k σ * tr h) := by
  have key := ricci_eq_sym k h ν σ
  rw [symmetrize h hsym] at key
  rw [key, hsym σ ν]
  ring

/-- The curvature of a ripple, multiplied by `k·k`, is built from the Ricci tensor alone.
This is the first-order form of the identity that makes curvature travel as a wave. -/
theorem ksq_mul_riemann (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ)
    (hsym : ∀ μ ν, h μ ν = h ν μ) (μ ν ρ σ : Fin 4) :
    ksq k * riemann k h μ ν ρ σ
      = k μ * k ρ * ricci k h ν σ + k ν * k σ * ricci k h μ ρ
        - k μ * k σ * ricci k h ν ρ - k ν * k ρ * ricci k h μ σ := by
  rw [ricci_eq k h hsym ν σ, ricci_eq k h hsym μ ρ, ricci_eq k h hsym ν ρ,
    ricci_eq k h hsym μ σ]
  simp only [riemann]
  ring

/-- The trace of the Einstein tensor is minus the curvature scalar. -/
theorem trace_einstein (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) :
    ∑ μ, sgn μ * einstein k h μ μ = -scalar k h := by
  simp only [einstein, scalar, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3, eta_00, eta_11,
    eta_22, eta_33]
  ring

/-- In empty space the Ricci tensor of a ripple vanishes. -/
theorem ricci_eq_zero_of_vacuum (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ)
    (hvac : ∀ μ ν, einstein k h μ ν = 0) (μ ν : Fin 4) : ricci k h μ ν = 0 := by
  have hs : scalar k h = 0 := by
    have t := trace_einstein k h
    simp only [hvac, mul_zero, Finset.sum_const_zero] at t
    linarith
  have e := hvac μ ν
  simp only [einstein, hs, mul_zero, sub_zero] at e
  exact e

/-- **Gravity's ripples travel at the top speed.** Take a ripple of the metric with wave
vector `k` in empty space, obeying Einstein's first-order equation. If it carries any
curvature at all, then `k·k = 0`: it moves at exactly the top speed. A ripple with
`k·k ≠ 0` and no source has no curvature. It is only a change of coordinates. -/
theorem ripples_travel_at_top_speed (k : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ)
    (hsym : ∀ μ ν, h μ ν = h ν μ) (hvac : ∀ μ ν, einstein k h μ ν = 0)
    (hcurv : ∃ μ ν ρ σ, riemann k h μ ν ρ σ ≠ 0) : ksq k = 0 := by
  obtain ⟨μ, ν, ρ, σ, hne⟩ := hcurv
  have key := ksq_mul_riemann k h hsym μ ν ρ σ
  simp only [ricci_eq_zero_of_vacuum k h hvac, mul_zero, add_zero, sub_zero] at key
  exact (mul_eq_zero.mp key).resolve_right hne

/-- Wave vector of a ripple moving up the z axis at the top speed. -/
def waveK : Fin 4 → ℝ := ![1, 0, 0, 1]

/-- A ripple of the metric that stretches x while it squeezes y. -/
def waveH : Fin 4 → Fin 4 → ℝ :=
  ![![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 0]]

theorem waveH_symm : ∀ μ ν, waveH μ ν = waveH ν μ := by
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> rfl

/-- **Such ripples exist.** The wave `waveH` solves Einstein's first-order equation in
empty space, carries curvature, and has `k·k = 0`. So the theorem above is not empty. -/
theorem gravitational_wave_exists :
    (∀ μ ν, waveH μ ν = waveH ν μ) ∧ (∀ μ ν, einstein waveK waveH μ ν = 0) ∧
      riemann waveK waveH 0 1 0 1 ≠ 0 ∧ ksq waveK = 0 := by
  have hk : ksq waveK = 0 := by
    simp only [ksq, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3, waveK, vec4_0, vec4_1,
      vec4_2, vec4_3]
    ring
  have hc : ∀ σ, contract waveK waveH σ = 0 := by
    refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    · simp only [contract, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3, waveK, waveH,
        vec4_0, vec4_1, vec4_2, vec4_3]
      ring
  have ht : tr waveH = 0 := by
    simp only [tr, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3, waveH, vec4_0, vec4_1,
      vec4_2, vec4_3]
    ring
  have hric : ∀ μ ν, ricci waveK waveH μ ν = 0 := by
    intro μ ν
    rw [ricci_eq waveK waveH waveH_symm μ ν, hc μ, hc ν, hk, ht]
    ring
  have hsc : scalar waveK waveH = 0 := by
    simp only [scalar, hric, mul_zero, Finset.sum_const_zero]
  refine ⟨waveH_symm, ?_, ?_, hk⟩
  · intro μ ν
    simp only [einstein, hric, hsc, mul_zero, sub_zero]
  · simp only [riemann, waveK, waveH, vec4_0, vec4_1]
    norm_num

/-- **Light travels at the top speed as well.** A wave of the spin-1 field in empty space
that carries any field strength has `k·k = 0`. Light and gravity's ripples share one
speed, as the neutron-star signal of 2017 showed. -/
theorem light_travels_at_top_speed (k A : Fin 4 → ℝ)
    (hvac : ∀ μ, candidate1 1 (-1) k A μ = 0)
    (hfield : ∃ μ ν, k μ * A ν - k ν * A μ ≠ 0) : ksq k = 0 := by
  obtain ⟨μ, ν, hne⟩ := hfield
  have key : ksq k * (k μ * A ν - k ν * A μ)
      = k μ * candidate1 1 (-1) k A ν - k ν * candidate1 1 (-1) k A μ := by
    simp only [candidate1]
    ring
  simp only [hvac, mul_zero, sub_zero] at key
  exact (mul_eq_zero.mp key).resolve_right hne

/-! ### Spin 0 cannot be gravity: it does not see light -/

/-- Energy and momentum of the spin-1 field with field strength `F`:
`T_{μν} = F_{μα} F_ν^α - (1/4) η_{μν} F·F`. -/
def maxwellStress (F : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  ∑ α, sgn α * F μ α * F ν α
    - 1 / 4 * (eta μ ν * ∑ α, ∑ β, sgn α * sgn β * F α β * F α β)

/-- **A spin-0 carrier cannot see light.** A spin-0 carrier can respond to one combination
only, the trace of the energy and momentum of its source. For light that trace is zero,
whatever the field is doing. -/
theorem maxwell_stress_traceless (F : Fin 4 → Fin 4 → ℝ) : tr (maxwellStress F) = 0 := by
  simp only [tr, maxwellStress, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3, eta_00, eta_11,
    eta_22, eta_33]
  ring

/-- Energy and momentum of a fluid at rest with energy density `ρ` and pressure `p`. -/
def fluidStress (ρ p : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![ρ, 0, 0, 0], ![0, p, 0, 0], ![0, 0, p, 0], ![0, 0, 0, p]]

/-- The one combination a spin-0 carrier responds to: energy density minus three times
pressure. (With the signs of this file the trace is `-ρ + 3 p`.) -/
theorem fluid_trace (ρ p : ℝ) : tr (fluidStress ρ p) = -ρ + 3 * p := by
  simp only [tr, fluidStress, Fin.sum_univ_four, sgn_0, sgn_1, sgn_2, sgn_3, vec4_0, vec4_1,
    vec4_2, vec4_3]
  ring

/-- For radiation the pressure is a third of the energy density, so the combination is zero. -/
theorem radiation_traceless (ρ : ℝ) : tr (fluidStress ρ (ρ / 3)) = 0 := by
  rw [fluid_trace]
  ring

/-! ### Spin 1 cannot be gravity either -/

/-- A particle that is its own antiparticle has no charge: the antiparticle carries the
opposite charge, so `q = -q`. Light is its own antiparticle. So a spin-1 force cannot act
on light. -/
theorem neutral_of_self_conjugate (q : ℝ) (h : q = -q) : q = 0 := by linarith

/-- A source at rest for a spin-1 carrier: charge `e`, no current. -/
def staticCurrent (e : ℝ) : Fin 4 → ℝ := ![e, 0, 0, 0]

/-- A source at rest for a spin-2 carrier: energy `m`, no momentum, no pressure. -/
def staticStress (m : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![m, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]

/-- Two charges at rest exchange a spin-1 carrier. The exchange is weighted by the product
of the two currents, and that is `-(e₁ e₂)`. -/
theorem static_spin_one (e₁ e₂ : ℝ) :
    ∑ μ, ∑ ν, eta μ ν * staticCurrent e₁ μ * staticCurrent e₂ ν = -(e₁ * e₂) := by
  simp only [Fin.sum_univ_four, staticCurrent, vec4_0, vec4_1, vec4_2, vec4_3, eta_00, eta_11,
    eta_22, eta_33, eta_01, eta_02, eta_03,
    eta_10, eta_12, eta_13, eta_20, eta_21, eta_23, eta_30, eta_31, eta_32]
  ring

/-- Two bodies at rest exchange a spin-2 carrier. The exchange is weighted by the two
sources joined through the spin-2 rule `(η η + η η - η η) / 2`, and that is `m₁ m₂ / 2`. -/
theorem static_spin_two (m₁ m₂ : ℝ) :
    ∑ μ, ∑ ν, ∑ ρ, ∑ σ,
      1 / 2 * (eta μ ρ * eta ν σ + eta μ σ * eta ν ρ - eta μ ν * eta ρ σ)
        * staticStress m₁ μ ν * staticStress m₂ ρ σ = m₁ * m₂ / 2 := by
  simp only [Fin.sum_univ_four, staticStress, vec4_0, vec4_1, vec4_2, vec4_3, eta_00, eta_11,
    eta_22, eta_33, eta_01, eta_02, eta_03,
    eta_10, eta_12, eta_13, eta_20, eta_21, eta_23, eta_30, eta_31, eta_32]
  ring

/-- **Like charges repel where masses attract, for two equal sources.** For two copies of
one source the spin-1 exchange and the spin-2 exchange have opposite signs, whatever the
signs of `e` and `m`. The sign decides between pulling and pushing. For two different
bodies, the sign of `m₁ m₂` matters. The positivity hypotheses appear in
`masses_attract_like_charges_repel`. The numerators of the two exchanges are written into
`static_spin_one` and `static_spin_two`. `Links.coulomb_weight_from_maxwell_equation` and
`Links.newton_weight_from_weak_field_equation` derive them from the field equations. -/
theorem spin_one_and_two_opposite (e m : ℝ) (he : e ≠ 0) (hm : m ≠ 0) :
    (∑ μ, ∑ ν, eta μ ν * staticCurrent e μ * staticCurrent e ν) < 0 ∧
      0 < ∑ μ, ∑ ν, ∑ ρ, ∑ σ,
        1 / 2 * (eta μ ρ * eta ν σ + eta μ σ * eta ν ρ - eta μ ν * eta ρ σ)
          * staticStress m μ ν * staticStress m ρ σ := by
  rw [static_spin_one, static_spin_two]
  constructor
  · have := mul_self_pos.mpr he
    linarith
  · have := mul_self_pos.mpr hm
    linarith

/-- **Like charges repel and all masses attract.** Two bodies at rest with energies `m₁`
and `m₂` above the vacuum and two charges `e₁` and `e₂` of the same sign.
We assume positive rest energies for both bodies. the energy bound alone gives a lower bound.
In the normalization shown, spin-2 exchange has a positive numerator and spin-1
exchange between like charges has a negative one. For the sign of the spin-2
response under a bound on the kinetic energy, see `GravitySign.static_response`. -/
theorem masses_attract_like_charges_repel (e₁ e₂ m₁ m₂ : ℝ) (he : 0 < e₁ * e₂)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (∑ μ, ∑ ν, eta μ ν * staticCurrent e₁ μ * staticCurrent e₂ ν) < 0 ∧
      0 < ∑ μ, ∑ ν, ∑ ρ, ∑ σ,
        1 / 2 * (eta μ ρ * eta ν σ + eta μ σ * eta ν ρ - eta μ ν * eta ρ σ)
          * staticStress m₁ μ ν * staticStress m₂ ρ σ := by
  rw [static_spin_one, static_spin_two]
  constructor
  · linarith
  · have := mul_pos hm₁ hm₂
    linarith

/-! ### Spin-1 carriers that carry charge: the charges form a symmetry group -/

section YangMills

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : Type*} [Fintype n]

theorem bracket_bracket (T : n → R) (f : n → n → n → ℂ)
    (hcl : ∀ a b, T a * T b - T b * T a = ∑ c, f a b c • T c) (a b c : n) :
    (T a * T b - T b * T a) * T c - T c * (T a * T b - T b * T a)
      = ∑ e, (∑ d, f a b d * f d c e) • T e := by
  have h1 : ∀ d, (f a b d • T d) * T c - T c * (f a b d • T d)
      = ∑ e, (f a b d * f d c e) • T e := by
    intro d
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hcl d c, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [smul_smul]
  rw [hcl a b, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_smul]

/-- **Charged carriers need a symmetry group.** Let several spin-1 carriers act on the
particles through matrices `T a`, one for each carrier, and suppose these matrices are
linearly independent (`hli`): no carrier's matrix is a mix of the others. Suppose acting in
two orders differs by a mix of the same matrices, with mixing numbers `f`. That is what it
means for the carriers to carry charge themselves. Then `f` obeys the two laws of a Lie
algebra: it changes sign when two carriers are swapped, and it obeys the Jacobi identity.
A Lie algebra is the infinitesimal form of a continuous symmetry group. Building the group
itself from it is not done here. -/
theorem charges_form_lie_algebra (T : n → R) (f : n → n → n → ℂ)
    (hli : LinearIndependent ℂ T)
    (hcl : ∀ a b, T a * T b - T b * T a = ∑ c, f a b c • T c) :
    (∀ a b c, f a b c = -f b a c) ∧
      ∀ a b c e, ∑ d, (f a b d * f d c e + f b c d * f d a e + f c a d * f d b e) = 0 := by
  have hli' := Fintype.linearIndependent_iff.mp hli
  constructor
  · intro a b c
    have h0 : ∑ c, (f a b c + f b a c) • T c = 0 := by
      simp only [add_smul, Finset.sum_add_distrib]
      rw [← hcl a b, ← hcl b a]
      abel
    have h1 : f a b c + f b a c = 0 := hli' (fun c => f a b c + f b a c) h0 c
    linear_combination h1
  · intro a b c e
    have h0 : ∑ e, (∑ d, (f a b d * f d c e + f b c d * f d a e + f c a d * f d b e)) • T e
        = 0 := by
      simp only [Finset.sum_add_distrib, add_smul]
      rw [← bracket_bracket T f hcl a b c, ← bracket_bracket T f hcl b c a,
        ← bracket_bracket T f hcl c a b]
      noncomm_ring
    exact hli' (fun e => ∑ d, (f a b d * f d c e + f b c d * f d a e + f c a d * f d b e)) h0 e

end YangMills

end

end Theory.Forces
