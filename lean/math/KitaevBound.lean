import math.ManyBitPauli

/-!
# Supersymmetry stays broken in the Kitaev ring below `α = π/(π+4)`

We bound the ground energy of `Theory.Kitaev.hamiltonian`.
Write `Q = charge L α`, `X = Σⱼ bⱼ` and `K = Σⱼ i(bⱼ₊₁ - bⱼ)cⱼ`.

* `anticomm`: on a ring of `L ≥ 2` sites `QX + XQ = 2(1-α)L + 2αK`, and
  `bsum_sq` gives `X² = L`.
* `hamiltonian_sub`: for all real `s, κ`,
  `H - (s((1-α)L - ακ) - s²L/2) = ½(Q - sX)ᴴ(Q - sX) + sα(K + κ)`. So if
  `α ≥ 0` and `K ≥ -κ`, every `s ≥ 0` gives `E ≥ s((1-α)L - ακ) - s²L/2`
  (`ground_ge_of_hop`), and when `ακ ≤ (1-α)L` the best `s` gives
  `E ≥ ((1-α)L - ακ)²/(2L)`.
* `hop_psd`: each term of `K` squares to `2`, so `K ≥ -√2 L`, and
  `ground_ge` (T1) gives `E ≥ (L/2)(1 - α(1+√2))²` for `0 ≤ α ≤ 1/(1+√2)`.
* `cert`, `hop_cot_psd`: a Fourier sum of squares gives the exact bound
  `K ≥ -2 cot(π/2L) ≥ -4L/π`, so `ground_ge_pi` (T3) gives
  `E ≥ (L/2)(1 - α(1+4/π))²` for `0 ≤ α ≤ π/(π+4)`, and `ground_ge_cot` gives
  `E ≥ ((1-α)L - 2α cot(π/2L))²/(2L)` when `0 ≤ α` and `2α cot(π/2L) ≤ (1-α)L`.
* `ground_half` (T2): at `α = 1/2` the ground energy of every ring is exactly `0`.
* `critical_window`: any critical coupling with the phase structure of
  `kitaevSupersymmetry` lies in `[π/(π+4), 1/2] = [0.4399…, 0.5]`; this is
  consistent with, and does not decide, the claimed window `(0.46, 0.47)`
  (`kitaevSupersymmetry_window`).
-/

set_option autoImplicit false

namespace Theory.Kitaev
open ManyBitPauli Filter Set
open scoped Topology ComplexOrder Matrix Fin.CommRing
noncomputable section

/-- Jordan–Wigner representation of the Majorana operators on a periodic ring. -/
def majorana {L : ℕ} (j : Fin L) (P : BitMat) : Register L :=
  piKron fun k => if k < j then Qubit.σz else if k = j then P else 1

def b {L : ℕ} (j : Fin L) := majorana j Qubit.σx
def c {L : ℕ} (j : Fin L) := majorana j Qubit.σy

/-- The successor wraps around the ring in the fermion variables. -/
def charge (L : ℕ) [NeZero L] (α : ℝ) : Register L :=
  ∑ j : Fin L, ((1 - (α : ℂ)) • b j + (Complex.I * α) • (b j * b (j + 1) * c j))

def hamiltonian (L : ℕ) [NeZero L] (α : ℝ) : Register L :=
  (1 / 2 : ℂ) • (charge L α)^2

/-- E is an attained spectral lower bound, including at degeneracies. -/
def ground (L : ℕ) [NeZero L] (α E : ℝ) : Prop :=
  let H := hamiltonian L α
  (H - (E : ℂ) • 1).PosSemidef ∧
    ∃ ψ : Bits L → ℂ, ψ ≠ 0 ∧ H *ᵥ ψ = (E : ℂ) • ψ

/-- A sharper single-transition hypothesis, independent of the proved restoration bounds. -/
def kitaevSupersymmetry : Prop :=
  ∃ αc : ℝ, 46 / 100 < αc ∧ αc < 47 / 100 ∧
    ∀ α : ℝ, α ∈ Icc 0 (1 / 2 : ℝ) →
      ∃ E : ℕ → ℝ, ∃ e : ℝ, (∀ n, Kitaev.ground (n+3) α (E n)) ∧
        Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧
        (α < αc → 0 < e) ∧ (αc ≤ α → e = 0)

end
end Theory.Kitaev

namespace Theory.KitaevBound
open Matrix Filter Set ManyBitPauli Kitaev
open scoped ComplexOrder Topology Real

noncomputable section

/-! ## Words in anticommuting elements -/

section Words
variable {R : Type*} [Ring R]

theorem anti_three {w x y z : R} (h1 : w * x = -(x * w)) (h2 : w * y = -(y * w))
    (h3 : w * z = -(z * w)) : x * y * z * w + w * (x * y * z) = 0 := by
  have e : w * (x * y * z) = -(x * y * z * w) := by
    calc w * (x * y * z) = w * x * y * z := by noncomm_ring
      _ = -(x * (w * y) * z) := by rw [h1]; noncomm_ring
      _ = x * y * (w * z) := by rw [h2]; noncomm_ring
      _ = -(x * y * z * w) := by rw [h3]; noncomm_ring
  rw [e, add_neg_cancel]

theorem anti_first {x y z : R} (hx : x * x = 1) (hyx : y * x = -(x * y))
    (hzx : z * x = -(x * z)) : x * y * z * x + x * (x * y * z) = y * z + y * z := by
  have e1 : x * y * z * x = y * z := by
    calc x * y * z * x = x * y * (z * x) := by noncomm_ring
      _ = -(x * (y * x) * z) := by rw [hzx]; noncomm_ring
      _ = x * x * y * z := by rw [hyx]; noncomm_ring
      _ = y * z := by rw [hx, one_mul]
  have e2 : x * (x * y * z) = y * z := by
    calc x * (x * y * z) = x * x * y * z := by noncomm_ring
      _ = y * z := by rw [hx, one_mul]
  rw [e1, e2]

theorem anti_mid {x y z : R} (hy : y * y = 1) (hyx : y * x = -(x * y))
    (hzy : z * y = -(y * z)) : x * y * z * y + y * (x * y * z) = -(x * z) + -(x * z) := by
  have e1 : x * y * z * y = -(x * z) := by
    calc x * y * z * y = x * y * (z * y) := by noncomm_ring
      _ = -(x * (y * y) * z) := by rw [hzy]; noncomm_ring
      _ = -(x * z) := by rw [hy, mul_one]
  have e2 : y * (x * y * z) = -(x * z) := by
    calc y * (x * y * z) = y * x * y * z := by noncomm_ring
      _ = -(x * (y * y) * z) := by rw [hyx]; noncomm_ring
      _ = -(x * z) := by rw [hy, mul_one]
  rw [e1, e2]

theorem reverse_three {x y z : R} (hyx : y * x = -(x * y)) (hzx : z * x = -(x * z))
    (hzy : z * y = -(y * z)) : z * y * x = -(x * y * z) := by
  calc z * y * x = -(y * z * x) := by rw [hzy]; noncomm_ring
    _ = y * x * z := by rw [mul_assoc y z x, hzx]; noncomm_ring
    _ = -(x * y * z) := by rw [hyx]; noncomm_ring

theorem comm_two {w x y : R} (h1 : w * x = -(x * w)) (h2 : w * y = -(y * w)) :
    w * (x * y) = x * y * w := by
  calc w * (x * y) = w * x * y := by noncomm_ring
    _ = -(x * (w * y)) := by rw [h1]; noncomm_ring
    _ = x * y * w := by rw [h2]; noncomm_ring

theorem comm_pairs {p q r t : R} (hpr : p * r = -(r * p)) (hpt : p * t = -(t * p))
    (hqr : q * r = -(r * q)) (hqt : q * t = -(t * q)) :
    p * q * (r * t) = r * t * (p * q) := by
  calc p * q * (r * t) = p * (q * (r * t)) := by noncomm_ring
    _ = p * (r * t * q) := by rw [comm_two hqr hqt]
    _ = p * (r * t) * q := by noncomm_ring
    _ = r * t * p * q := by rw [comm_two hpr hpt]
    _ = r * t * (p * q) := by noncomm_ring

end Words

/-! ## Pauli relations on one site -/

theorem sz_sq : Qubit.σz * Qubit.σz = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Qubit.σz, Matrix.mul_apply, Fin.sum_univ_two]

theorem sx_sq : Qubit.σx * Qubit.σx = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Qubit.σx, Matrix.mul_apply, Fin.sum_univ_two]

theorem sy_sq : Qubit.σy * Qubit.σy = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Qubit.σy, Matrix.mul_apply, Fin.sum_univ_two]

theorem sx_sz : Qubit.σx * Qubit.σz = -(Qubit.σz * Qubit.σx) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Qubit.σz, Qubit.σx, Matrix.mul_apply, Fin.sum_univ_two]

theorem sy_sz : Qubit.σy * Qubit.σz = -(Qubit.σz * Qubit.σy) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Qubit.σz, Qubit.σy, Matrix.mul_apply, Fin.sum_univ_two]

theorem sx_sy : Qubit.σx * Qubit.σy = -(Qubit.σy * Qubit.σx) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Qubit.σx, Qubit.σy, Matrix.mul_apply, Fin.sum_univ_two]

theorem sx_herm : Qubit.σxᴴ = Qubit.σx := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Qubit.σx, Matrix.conjTranspose_apply]

theorem sy_herm : Qubit.σyᴴ = Qubit.σy := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Qubit.σy, Matrix.conjTranspose_apply]

theorem sz_herm : Qubit.σzᴴ = Qubit.σz := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Qubit.σz, Matrix.conjTranspose_apply]

/-! ## The Jordan–Wigner Majoranas -/

variable {L : ℕ}

theorem majorana_sq (j : Fin L) {P : BitMat} (hP : P * P = 1) :
    majorana j P * majorana j P = 1 := by
  unfold majorana
  rw [piKron_mul]
  convert (piKron_one (m := L)) using 2
  funext k
  split_ifs <;> simp [sz_sq, hP]

theorem majorana_herm (j : Fin L) {P : BitMat} (hP : Pᴴ = P) :
    (majorana j P)ᴴ = majorana j P := by
  unfold majorana
  rw [piKron_star]
  congr 1
  funext k
  split_ifs <;> simp [sz_herm, hP]

/-- Flipping the sign of one tensor factor flips the sign of the product. -/
theorem piKron_neg_at (E : Fin L → BitMat) (j : Fin L) :
    piKron (Function.update E j (-E j)) = -piKron E := by
  ext x y
  simp only [piKron_apply, Matrix.neg_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun k => E k (x k) (y k)) (Finset.mem_univ j)]
  have h : ∀ k ∈ Finset.univ.erase j,
      Function.update E j (-E j) k (x k) (y k) = E k (x k) (y k) := by
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [Finset.prod_congr rfl h]
  simp [Function.update_self]

theorem majorana_anti_lt {j k : Fin L} (hjk : j < k) (P R : BitMat)
    (hP : P * Qubit.σz = -(Qubit.σz * P)) :
    majorana j P * majorana k R = -(majorana k R * majorana j P) := by
  unfold majorana
  rw [piKron_mul, piKron_mul, ← piKron_neg_at _ j]
  congr 1
  funext m
  by_cases hm : m = j
  · subst hm
    simp [hjk, hP]
  · rw [Function.update_of_ne hm]
    rcases lt_trichotomy m j with h | h | h
    · have hk : m < k := h.trans hjk
      simp [h, hk]
    · exact absurd h hm
    · simp only [show ¬ m < j from not_lt.mpr h.le, hm, ite_false]
      rcases lt_trichotomy m k with h2 | h2 | h2
      · simp [h2]
      · subst h2; simp
      · simp [show ¬ m < k from not_lt.mpr h2.le, h2.ne']

theorem majorana_anti_same (j : Fin L) (P R : BitMat) (hPR : P * R = -(R * P)) :
    majorana j P * majorana j R = -(majorana j R * majorana j P) := by
  unfold majorana
  rw [piKron_mul, piKron_mul, ← piKron_neg_at _ j]
  congr 1
  funext m
  by_cases hm : m = j
  · subst hm; simp [hPR]
  · rw [Function.update_of_ne hm]
    split_ifs <;> simp

theorem b_sq (j : Fin L) : b j * b j = 1 := majorana_sq j sx_sq
theorem c_sq (j : Fin L) : c j * c j = 1 := majorana_sq j sy_sq
theorem b_herm (j : Fin L) : (b j)ᴴ = b j := majorana_herm j sx_herm
theorem c_herm (j : Fin L) : (c j)ᴴ = c j := majorana_herm j sy_herm

theorem b_anti {j k : Fin L} (h : j ≠ k) : b j * b k = -(b k * b j) := by
  unfold b
  rcases lt_or_gt_of_ne h with h | h
  · exact majorana_anti_lt h _ _ sx_sz
  · rw [majorana_anti_lt h Qubit.σx Qubit.σx sx_sz, neg_neg]

theorem c_anti {j k : Fin L} (h : j ≠ k) : c j * c k = -(c k * c j) := by
  unfold c
  rcases lt_or_gt_of_ne h with h | h
  · exact majorana_anti_lt h _ _ sy_sz
  · rw [majorana_anti_lt h Qubit.σy Qubit.σy sy_sz, neg_neg]

theorem bc_anti (j k : Fin L) : b j * c k = -(c k * b j) := by
  unfold b c
  rcases lt_trichotomy j k with h | h | h
  · exact majorana_anti_lt h _ _ sx_sz
  · subst h; exact majorana_anti_same j _ _ sx_sy
  · rw [majorana_anti_lt h Qubit.σy Qubit.σx sy_sz, neg_neg]

theorem cb_anti (j k : Fin L) : c j * b k = -(b k * c j) := by
  rw [bc_anti k j, neg_neg]

theorem b_anticomm (j k : Fin L) :
    b j * b k + b k * b j = if j = k then (2 : ℂ) • (1 : Register L) else 0 := by
  by_cases h : j = k
  · subst h; rw [ite_eq_left rfl, b_sq, two_smul]
  · rw [ite_eq_right h, b_anti h, neg_add_cancel]

theorem succ_ne [NeZero L] (hL : 2 ≤ L) (j : Fin L) : j + 1 ≠ j := by
  intro h
  have h1 : (1 : Fin L) = 0 := add_eq_left.mp h
  have h2 := congrArg Fin.val h1
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at h2
  exact one_ne_zero h2

/-! ## Weighted sums of anticommuting Majoranas -/

/-- A real combination of pairwise anticommuting involutions squares to the
squared length of its coefficient vector. -/
theorem family_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℂ) (γ : ι → Register L)
    (hsym : ∀ j k, γ j * γ k + γ k * γ j = if j = k then (2 : ℂ) • (1 : Register L) else 0) :
    (∑ j, u j • γ j) * (∑ j, u j • γ j) = (∑ j, u j * u j) • (1 : Register L) := by
  have h1 : (∑ j, u j • γ j) * (∑ j, u j • γ j) = ∑ j, ∑ k, (u j * u k) • (γ j * γ k) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
    rw [smul_mul_smul_comm]
  have h2 : ∑ j, ∑ k, (u j * u k) • (γ j * γ k) = ∑ j, ∑ k, (u j * u k) • (γ k * γ j) := by
    refine (Finset.sum_comm).trans ?_
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
    rw [mul_comm (u k)]
  have h3 : (2 : ℂ) • ∑ j, ∑ k, (u j * u k) • (γ j * γ k) =
      (2 : ℂ) • ((∑ j, u j * u j) • (1 : Register L)) := by
    rw [two_smul]
    nth_rewrite 2 [h2]
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, ← smul_add, hsym, smul_ite, smul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_smul, smul_smul]
    module
  rw [h1]
  exact smul_right_injective _ two_ne_zero h3

/-- The sum of the `b` Majoranas. -/
def bsum (L : ℕ) : Register L := ∑ j : Fin L, b j

theorem bsum_herm : (bsum L)ᴴ = bsum L := by
  simp only [bsum, conjTranspose_sum, b_herm]

theorem bsum_sq : bsum L * bsum L = (L : ℂ) • (1 : Register L) := by
  have e : bsum L = ∑ j : Fin L, (1 : ℂ) • b j := by simp [bsum]
  rw [e, family_sq (fun _ => 1) b b_anticomm]
  simp

/-- One term `i(bⱼ₊₁ - bⱼ)cⱼ` of the free-fermion operator `K`. -/
def hopTerm [NeZero L] (j : Fin L) : Register L := Complex.I • ((b (j + 1) - b j) * c j)

/-- The free-fermion operator `K = Σⱼ i(bⱼ₊₁ - bⱼ)cⱼ`. -/
def hop (L : ℕ) [NeZero L] : Register L := ∑ j : Fin L, hopTerm j

/-! ## The anticommutator of the supercharge with `X` -/

theorem cubic_b [NeZero L] (hL : 2 ≤ L) (j k : Fin L) :
    b j * b (j + 1) * c j * b k + b k * (b j * b (j + 1) * c j) =
      (if k = j then b (j + 1) * c j + b (j + 1) * c j else 0) +
        (if k = j + 1 then -(b j * c j) + -(b j * c j) else 0) := by
  have hj := succ_ne hL j
  by_cases hk : k = j
  · subst hk
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm hj), add_zero]
    exact anti_first (b_sq k) (b_anti hj) (cb_anti k k)
  · rw [ite_eq_right hk]
    by_cases hk' : k = j + 1
    · subst hk'
      rw [ite_eq_left rfl, zero_add]
      exact anti_mid (b_sq (j + 1)) (b_anti hj) (cb_anti j (j + 1))
    · rw [ite_eq_right hk', add_zero]
      exact anti_three (b_anti hk) (b_anti hk') (bc_anti k j)

theorem anticomm [NeZero L] (hL : 2 ≤ L) (α : ℝ) :
    charge L α * bsum L + bsum L * charge L α =
      ((2 * (1 - α) * L : ℝ) : ℂ) • (1 : Register L) + ((2 * α : ℝ) : ℂ) • hop L := by
  set q : Fin L → Register L := fun j =>
    (1 - (α : ℂ)) • b j + (Complex.I * α) • (b j * b (j + 1) * c j) with hq
  have hQ : charge L α = ∑ j, q j := rfl
  have e1 : charge L α * bsum L = ∑ j, ∑ k, q j * b k := by
    rw [hQ, bsum, Finset.sum_mul_sum]
  have e2 : bsum L * charge L α = ∑ j, ∑ k, b k * q j := by
    rw [hQ, bsum, Finset.sum_mul_sum]
    exact Finset.sum_comm
  have term : ∀ j, ∑ k, (q j * b k + b k * q j) =
      ((2 * (1 - α) : ℝ) : ℂ) • (1 : Register L) + ((2 * α : ℝ) : ℂ) • hopTerm j := by
    intro j
    have hsplit : ∀ k, q j * b k + b k * q j =
        (1 - (α : ℂ)) • (b j * b k + b k * b j) +
          (Complex.I * α) • (b j * b (j + 1) * c j * b k + b k * (b j * b (j + 1) * c j)) := by
      intro k
      simp only [hq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add]
      abel
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.smul_sum, cubic_b hL, b_anticomm,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hopTerm, sub_mul]
    push_cast
    module
  rw [e1, e2, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, term, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum]
  rw [hop]
  push_cast
  module

/-! ## Hermiticity -/

theorem cubic_herm [NeZero L] (hL : 2 ≤ L) (j : Fin L) :
    (b j * b (j + 1) * c j)ᴴ = -(b j * b (j + 1) * c j) := by
  rw [conjTranspose_mul, conjTranspose_mul, b_herm, b_herm, c_herm, ← mul_assoc]
  exact reverse_three (b_anti (succ_ne hL j)) (cb_anti j j) (cb_anti j (j + 1))

theorem charge_herm [NeZero L] (hL : 2 ≤ L) (α : ℝ) : (charge L α)ᴴ = charge L α := by
  rw [charge, conjTranspose_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, b_herm, cubic_herm hL j,
    smul_neg, ← neg_smul]
  have e1 : star (1 - (α : ℂ)) = 1 - (α : ℂ) := by simp
  have e2 : -star (Complex.I * (α : ℂ)) = Complex.I * (α : ℂ) := by simp
  rw [e1, e2]

theorem hopTerm_herm [NeZero L] (j : Fin L) : (hopTerm j)ᴴ = hopTerm j := by
  rw [hopTerm, conjTranspose_smul, conjTranspose_mul, conjTranspose_sub, b_herm, b_herm,
    c_herm, mul_sub, cb_anti j (j + 1), cb_anti j j, sub_mul, Complex.star_def, Complex.conj_I]
  module

/-! ## The bound `K ≥ -√2 L` -/

theorem hopTerm_sq [NeZero L] (hL : 2 ≤ L) (j : Fin L) :
    hopTerm j * hopTerm j = (2 : ℂ) • (1 : Register L) := by
  set D := b (j + 1) - b j with hD
  have hDD : D * D = (2 : ℂ) • (1 : Register L) := by
    rw [hD, sub_mul, mul_sub, mul_sub, b_sq, b_sq, b_anti (succ_ne hL j), two_smul]
    abel
  have hcD : c j * D = -(D * c j) := by
    rw [hD, mul_sub, sub_mul, cb_anti j (j + 1), cb_anti j j]
    abel
  have h1 : (D * c j) * (D * c j) = -((2 : ℂ) • (1 : Register L)) := by
    calc (D * c j) * (D * c j) = D * (c j * D) * c j := by noncomm_ring
      _ = -(D * D * (c j * c j)) := by rw [hcD]; noncomm_ring
      _ = -((2 : ℂ) • (1 : Register L)) := by rw [hDD, c_sq, mul_one]
  rw [hopTerm, ← hD, smul_mul_smul_comm, h1, Complex.I_mul_I, neg_one_smul, neg_neg]

/-- A Hermitian matrix whose square is `2` is at least `-√2`. -/
theorem psd_of_sq {M : Register L} (hM : Mᴴ = M) (hsq : M * M = (2 : ℂ) • (1 : Register L)) :
    (M + ((√2 : ℝ) : ℂ) • (1 : Register L)).PosSemidef := by
  set N := M + ((√2 : ℝ) : ℂ) • (1 : Register L) with hN
  have hr : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hNN : Nᴴ * N = ((2 * √2 : ℝ) : ℂ) • N := by
    rw [hN, conjTranspose_add, hM, conjTranspose_smul, conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal]
    push_cast
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
      smul_add, mul_assoc, hsq, hr]
    module
  have hpos : (0 : ℝ) < 2 * √2 := by positivity
  have e : N = ((1 / (2 * √2) : ℝ) : ℂ) • (Nᴴ * N) := by
    rw [hNN, smul_smul, ← Complex.ofReal_mul, one_div_mul_cancel hpos.ne', Complex.ofReal_one,
      one_smul]
  rw [e]
  exact (posSemidef_conjTranspose_mul_self N).smul
    (Complex.zero_le_real.mpr (by positivity))

theorem hop_psd [NeZero L] (hL : 2 ≤ L) :
    (hop L + ((√2 * L : ℝ) : ℂ) • (1 : Register L)).PosSemidef := by
  have e : hop L + ((√2 * L : ℝ) : ℂ) • (1 : Register L) =
      ∑ j : Fin L, (hopTerm j + ((√2 : ℝ) : ℂ) • (1 : Register L)) := by
    rw [Finset.sum_add_distrib, hop, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    module
  rw [e]
  exact posSemidef_sum _ (fun j _ => psd_of_sq (hopTerm_herm j) (hopTerm_sq hL j))

/-! ## The ground-energy bound -/

/-- For all real `s` and `κ`,
`H - (s((1-α)L - ακ) - s²L/2) = ½(Q - sX)ᴴ(Q - sX) + sα(K + κ)`. -/
theorem hamiltonian_sub [NeZero L] (hL : 2 ≤ L) (α s κ : ℝ) :
    hamiltonian L α - ((s * ((1 - α) * L - α * κ) - s ^ 2 * L / 2 : ℝ) : ℂ) • (1 : Register L) =
      ((1 / 2 : ℝ) : ℂ) • ((charge L α - (s : ℂ) • bsum L)ᴴ * (charge L α - (s : ℂ) • bsum L)) +
        ((s * α : ℝ) : ℂ) • (hop L + (κ : ℂ) • (1 : Register L)) := by
  have expand : (charge L α - (s : ℂ) • bsum L) * (charge L α - (s : ℂ) • bsum L) =
      charge L α * charge L α - (s : ℂ) • (charge L α * bsum L + bsum L * charge L α) +
        ((s : ℂ) * (s : ℂ)) • (bsum L * bsum L) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    module
  rw [conjTranspose_sub, conjTranspose_smul, charge_herm hL, bsum_herm, Complex.star_def,
    Complex.conj_ofReal, expand, anticomm hL, bsum_sq, hamiltonian, pow_two (charge L α)]
  push_cast
  module

/-- If `K + κ ≥ 0`, then `H ≥ s((1-α)L - ακ) - s²L/2` for all `s, α ≥ 0`. -/
theorem hamiltonian_sub_psd [NeZero L] (hL : 2 ≤ L) {α s κ : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (hκ : (hop L + (κ : ℂ) • (1 : Register L)).PosSemidef) :
    (hamiltonian L α -
      ((s * ((1 - α) * L - α * κ) - s ^ 2 * L / 2 : ℝ) : ℂ) • (1 : Register L)).PosSemidef := by
  rw [hamiltonian_sub hL α s κ]
  refine PosSemidef.add ?_ ?_
  · exact (posSemidef_conjTranspose_mul_self _).smul (Complex.zero_le_real.mpr (by norm_num))
  · exact hκ.smul (Complex.zero_le_real.mpr (mul_nonneg hs hα))

/-- An eigenvalue lies above every operator lower bound. -/
theorem eigen_ge {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} {μ E : ℝ}
    (h : (H - (μ : ℂ) • (1 : Matrix n n ℂ)).PosSemidef) {ψ : n → ℂ} (hψ : ψ ≠ 0)
    (he : H *ᵥ ψ = (E : ℂ) • ψ) : μ ≤ E := by
  have h1 := h.dotProduct_mulVec_nonneg ψ
  rw [sub_mulVec, he, smul_mulVec, one_mulVec, ← sub_smul, dotProduct_smul, smul_eq_mul] at h1
  have h2 : 0 < star ψ ⬝ᵥ ψ := dotProduct_star_self_pos_iff.mpr hψ
  by_contra hlt
  push Not at hlt
  have h3 : ((E : ℂ) - (μ : ℂ)) < 0 := by
    rw [← Complex.ofReal_sub]
    exact_mod_cast sub_neg.mpr hlt
  exact lt_irrefl _ (lt_of_le_of_lt h1 (mul_neg_of_neg_of_pos h3 h2))

/-- Every eigenvalue of `H` is at least `s((1-α)L - ακ) - s²L/2` when `K + κ ≥ 0`. -/
theorem ground_ge_of_hop [NeZero L] (hL : 2 ≤ L) {α s κ E : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (hκ : (hop L + (κ : ℂ) • (1 : Register L)).PosSemidef) (hg : ground L α E) :
    s * ((1 - α) * L - α * κ) - s ^ 2 * L / 2 ≤ E := by
  obtain ⟨-, ψ, hψ, he⟩ : _ ∧ ∃ ψ : Bits L → ℂ, ψ ≠ 0 ∧ hamiltonian L α *ᵥ ψ = (E : ℂ) • ψ := hg
  exact eigen_ge (hamiltonian_sub_psd hL hα hs hκ) hψ he

/-- **T1.** On a ring of `L ≥ 2` sites with `0 ≤ α ≤ 1/(1+√2)`, the ground
energy is at least `(L/2)(1 - α(1+√2))²`. -/
theorem ground_ge [NeZero L] (hL : 2 ≤ L) {α E : ℝ} (hα : 0 ≤ α) (hs : α * (1 + √2) ≤ 1)
    (hg : ground L α E) : (L / 2 : ℝ) * (1 - α * (1 + √2)) ^ 2 ≤ E := by
  have h := ground_ge_of_hop hL hα (s := 1 - α * (1 + √2)) (by linarith) (hop_psd hL) hg
  calc (L / 2 : ℝ) * (1 - α * (1 + √2)) ^ 2 =
      (1 - α * (1 + √2)) * ((1 - α) * L - α * (√2 * L)) -
        (1 - α * (1 + √2)) ^ 2 * L / 2 := by ring
    _ ≤ E := h

/-- The same bound in the indexing of `kitaevSupersymmetry`. -/
theorem ground_ge' (n : ℕ) {α E : ℝ} (hα : 0 ≤ α) (hs : α * (1 + √2) ≤ 1)
    (hg : ground (n + 3) α E) : ((n + 3 : ℕ) / 2 : ℝ) * (1 - α * (1 + √2)) ^ 2 ≤ E :=
  ground_ge (by omega) hα hs hg

/-- A linear lower bound on ground energies bounds the limiting energy density. -/
theorem density_of {c : ℝ} {E : ℕ → ℝ} {e : ℝ} (hc : ∀ n, c * ((n + 3 : ℕ) : ℝ) ≤ E n)
    (lim : Tendsto (fun n => E n / ((n + 3 : ℕ) : ℝ)) atTop (𝓝 e)) : c ≤ e := by
  refine ge_of_tendsto lim (Eventually.of_forall fun n => ?_)
  have hpos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hpos]
  exact hc n

/-- The energy density of any convergent sequence of ground energies is at
least `(1 - α(1+√2))²/2`, which is positive for `α < 1/(1+√2)`. -/
theorem density_ge {α : ℝ} (hα : 0 ≤ α) (hs : α * (1 + √2) ≤ 1) {E : ℕ → ℝ} {e : ℝ}
    (hE : ∀ n, ground (n + 3) α (E n))
    (lim : Tendsto (fun n => E n / ((n + 3 : ℕ) : ℝ)) atTop (𝓝 e)) :
    (1 - α * (1 + √2)) ^ 2 / 2 ≤ e := by
  refine density_of (fun n => ?_) lim
  have h := ground_ge' n hα hs (hE n)
  linarith

/-- A critical coupling with the phase structure of `kitaevSupersymmetry` lies
above every `c ∈ (0, 1/2]` below which all limiting energy densities are positive. -/
theorem critical_of {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 2)
    (hpos : ∀ α, 0 ≤ α → α < c → ∀ (E : ℕ → ℝ) (e : ℝ), (∀ n, ground (n + 3) α (E n)) →
      Tendsto (fun n => E n / ((n + 3 : ℕ) : ℝ)) atTop (𝓝 e) → 0 < e)
    (αc : ℝ)
    (h : ∀ α : ℝ, α ∈ Icc 0 (1 / 2 : ℝ) →
      ∃ E : ℕ → ℝ, ∃ e : ℝ, (∀ n, ground (n + 3) α (E n)) ∧
        Tendsto (fun n => E n / ((n + 3 : ℕ) : ℝ)) atTop (𝓝 e) ∧
        (α < αc → 0 < e) ∧ (αc ≤ α → e = 0)) :
    c ≤ αc := by
  by_contra hlt
  push Not at hlt
  have hα0 : 0 ≤ max αc 0 := le_max_right _ _
  have hαc : max αc 0 < c := max_lt hlt hc0
  obtain ⟨E, e, hE, lim, -, zero⟩ := h (max αc 0) ⟨hα0, by linarith⟩
  have he := hpos _ hα0 hαc E e hE lim
  rw [zero (le_max_left _ _)] at he
  exact lt_irrefl _ he

/-- Any critical coupling with the phase structure of `kitaevSupersymmetry`
is at least `1/(1+√2) = 0.4142…`. -/
theorem critical_ge (αc : ℝ)
    (h : ∀ α : ℝ, α ∈ Icc 0 (1 / 2 : ℝ) →
      ∃ E : ℕ → ℝ, ∃ e : ℝ, (∀ n, ground (n + 3) α (E n)) ∧
        Tendsto (fun n => E n / ((n + 3 : ℕ) : ℝ)) atTop (𝓝 e) ∧
        (α < αc → 0 < e) ∧ (αc ≤ α → e = 0)) :
    1 / (1 + √2) ≤ αc := by
  have hr : (0 : ℝ) < 1 + √2 := by positivity
  have hsqrt : (1 : ℝ) < √2 := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  refine critical_of (by positivity) ?_ ?_ αc h
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · intro α hα hlt E e hE lim
    have hs : α * (1 + √2) < 1 := (lt_div_iff₀ hr).mp hlt
    have hd := density_ge hα hs.le hE lim
    have : 0 < (1 - α * (1 + √2)) ^ 2 / 2 := by
      have : 0 < 1 - α * (1 + √2) := by linarith
      positivity
    linarith

/-! ## Exact zero modes at `α = 1/2` -/

/-- The commuting involutions `i bⱼ₊₁ cⱼ`. -/
def bond [NeZero L] (j : Fin L) : Register L := Complex.I • (b (j + 1) * c j)

theorem bond_sq [NeZero L] (j : Fin L) : bond j * bond j = 1 := by
  have h : (b (j + 1) * c j) * (b (j + 1) * c j) = -1 := by
    calc (b (j + 1) * c j) * (b (j + 1) * c j) = b (j + 1) * (c j * b (j + 1)) * c j := by
          noncomm_ring
      _ = -(b (j + 1) * b (j + 1) * (c j * c j)) := by rw [cb_anti]; noncomm_ring
      _ = -1 := by rw [b_sq, c_sq, one_mul]
  rw [bond, smul_mul_smul_comm, h, Complex.I_mul_I, neg_one_smul, neg_neg]

theorem bond_comm [NeZero L] (i j : Fin L) : bond i * bond j = bond j * bond i := by
  by_cases h : i = j
  · rw [h]
  · have h' : i + 1 ≠ j + 1 := fun e => h (add_right_cancel e)
    rw [bond, bond, smul_mul_smul_comm, smul_mul_smul_comm,
      comm_pairs (b_anti h') (bc_anti (i + 1) j) (cb_anti i (j + 1)) (c_anti h)]

theorem c_bond_comm [NeZero L] {m j : Fin L} (h : m ≠ j) : c m * bond j = bond j * c m := by
  rw [bond, mul_smul_comm, smul_mul_assoc, comm_two (cb_anti m (j + 1)) (c_anti h)]

theorem c_bond_anti [NeZero L] (j : Fin L) : c j * bond j = -(bond j * c j) := by
  rw [bond, mul_smul_comm, smul_mul_assoc, ← smul_neg]
  congr 1
  calc c j * (b (j + 1) * c j) = c j * b (j + 1) * c j := by noncomm_ring
    _ = -(b (j + 1) * c j * c j) := by rw [cb_anti]; noncomm_ring

theorem val_ofNat_lt [NeZero L] {k : ℕ} (h : k < L) : (Fin.ofNat L k).val = k := by
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt h]

/-- `zeroProj L k = ∏_{j<k} (1 - bondⱼ)/2`. -/
def zeroProj (L : ℕ) [NeZero L] : ℕ → Register L
  | 0 => 1
  | k + 1 => zeroProj L k * ((1 / 2 : ℂ) • (1 - bond (Fin.ofNat L k)))

theorem bond_zeroProj_comm [NeZero L] (i : Fin L) (k : ℕ) :
    bond i * zeroProj L k = zeroProj L k * bond i := by
  induction k with
  | zero => simp [zeroProj]
  | succ k ih =>
    rw [zeroProj, ← mul_assoc, ih, mul_assoc, mul_assoc, mul_smul_comm, smul_mul_assoc, mul_sub,
      sub_mul, mul_one, one_mul, bond_comm]

theorem c_zeroProj_comm [NeZero L] (m : Fin L) (k : ℕ) (hk : k ≤ m.val) :
    c m * zeroProj L k = zeroProj L k * c m := by
  induction k with
  | zero => simp [zeroProj]
  | succ k ih =>
    have hne : Fin.ofNat L k ≠ m := by
      intro h
      have := congrArg Fin.val h
      rw [val_ofNat_lt (by have := m.isLt; omega)] at this
      omega
    rw [zeroProj, ← mul_assoc, ih (by omega), mul_assoc, mul_assoc, mul_smul_comm, smul_mul_assoc,
      mul_sub, sub_mul, mul_one, one_mul, c_bond_comm (Ne.symm hne)]

theorem bond_zeroProj [NeZero L] (k : ℕ) (hk : k ≤ L) (j : Fin L) (hj : j.val < k) :
    bond j * zeroProj L k = -zeroProj L k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [zeroProj, ← mul_assoc]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h | h
    · rw [ih (by omega) h, neg_mul]
    · have hjk : Fin.ofNat L k = j := Fin.ext (by rw [val_ofNat_lt (by omega), h])
      have key : bond j * ((1 / 2 : ℂ) • (1 - bond j)) = -((1 / 2 : ℂ) • (1 - bond j)) := by
        rw [mul_smul_comm, mul_sub, mul_one, bond_sq, ← smul_neg, neg_sub]
      rw [hjk, bond_zeroProj_comm, mul_assoc, key, mul_neg]

theorem trace_zeroProj [NeZero L] (k : ℕ) (hk : k ≤ L) :
    (2 : ℂ) ^ k * (zeroProj L k).trace = 2 ^ L := by
  induction k with
  | zero => simp [zeroProj, Matrix.trace_one]
  | succ k ih =>
    set m : Fin L := Fin.ofNat L k with hm
    have hmv : m.val = k := val_ofNat_lt (by omega)
    have hc := c_zeroProj_comm m k (by omega)
    have h1 : (zeroProj L k * bond m).trace = -(zeroProj L k * bond m).trace := by
      calc (zeroProj L k * bond m).trace = (zeroProj L k * bond m * c m * c m).trace := by
            rw [mul_assoc (zeroProj L k * bond m) (c m), c_sq, mul_one]
        _ = (c m * (zeroProj L k * bond m * c m)).trace := by rw [Matrix.trace_mul_comm]
        _ = (-(zeroProj L k * bond m)).trace := by
          congr 1
          calc c m * (zeroProj L k * bond m * c m) = c m * zeroProj L k * bond m * c m := by
                noncomm_ring
            _ = zeroProj L k * (c m * bond m) * c m := by rw [hc]; noncomm_ring
            _ = -(zeroProj L k * bond m * (c m * c m)) := by rw [c_bond_anti]; noncomm_ring
            _ = -(zeroProj L k * bond m) := by rw [c_sq, mul_one]
        _ = -(zeroProj L k * bond m).trace := Matrix.trace_neg _
    have h0 : (zeroProj L k * bond m).trace = 0 := by linear_combination h1 / 2
    rw [zeroProj, ← hm, mul_smul_comm, Matrix.trace_smul, mul_sub, mul_one, Matrix.trace_sub, h0,
      sub_zero, smul_eq_mul, ← ih (by omega), pow_succ]
    ring

theorem zeroProj_ne [NeZero L] : zeroProj L L ≠ 0 := by
  intro h
  have := trace_zeroProj (L := L) L le_rfl
  rw [h, Matrix.trace_zero, mul_zero] at this
  exact (pow_ne_zero L two_ne_zero) this.symm

theorem charge_half_zeroProj [NeZero L] : charge L (1 / 2) * zeroProj L L = 0 := by
  rw [charge, Finset.sum_mul]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have hG : bond j * zeroProj L L = -zeroProj L L := bond_zeroProj L le_rfl j j.isLt
  have e : ((1 - ((1 / 2 : ℝ) : ℂ)) • b j + (Complex.I * ((1 / 2 : ℝ) : ℂ)) •
      (b j * b (j + 1) * c j)) * zeroProj L L =
      (1 / 2 : ℂ) • (b j * zeroProj L L) + (1 / 2 : ℂ) • (b j * (bond j * zeroProj L L)) := by
    rw [bond]
    simp only [add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    push_cast
    module
  refine e.trans ?_
  rw [hG, mul_neg, smul_neg, add_neg_cancel]

/-- **T2.** At `α = 1/2` every ring of `L ≥ 2` sites has ground energy exactly `0`. -/
theorem ground_half [NeZero L] (hL : 2 ≤ L) : ground L (1 / 2) 0 := by
  show (hamiltonian L (1 / 2) - ((0 : ℝ) : ℂ) • (1 : Register L)).PosSemidef ∧
    ∃ ψ : Bits L → ℂ, ψ ≠ 0 ∧ hamiltonian L (1 / 2) *ᵥ ψ = ((0 : ℝ) : ℂ) • ψ
  refine ⟨?_, ?_⟩
  · have e : hamiltonian L (1 / 2) - ((0 : ℝ) : ℂ) • (1 : Register L) =
        ((1 / 2 : ℝ) : ℂ) • ((charge L (1 / 2))ᴴ * charge L (1 / 2)) := by
      rw [charge_herm hL, hamiltonian, pow_two]
      push_cast
      simp
    rw [e]
    exact (posSemidef_conjTranspose_mul_self _).smul (Complex.zero_le_real.mpr (by norm_num))
  · obtain ⟨x, y, hxy⟩ : ∃ x y, zeroProj L L x y ≠ 0 := by
      by_contra h
      push Not at h
      exact zeroProj_ne (Matrix.ext h)
    refine ⟨fun x => zeroProj L L x y, fun h => hxy (congrFun h x), ?_⟩
    have hQψ : charge L (1 / 2) *ᵥ (fun x => zeroProj L L x y) = 0 := by
      funext x
      have := congrFun (congrFun (charge_half_zeroProj (L := L)) x) y
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    rw [hamiltonian, pow_two, smul_mulVec, ← mulVec_mulVec, hQψ, mulVec_zero, smul_zero]
    simp

/-- **T2** in the indexing of `kitaevSupersymmetry`. -/
theorem ground_half' (n : ℕ) : ground (n + 3) (1 / 2) 0 := ground_half (by omega)

/-- The ground energy is unique. -/
theorem ground_unique [NeZero L] {α E E' : ℝ} (h : ground L α E) (h' : ground L α E') :
    E = E' := by
  obtain ⟨hp, ψ, hψ, he⟩ : (hamiltonian L α - (E : ℂ) • (1 : Register L)).PosSemidef ∧
      ∃ ψ : Bits L → ℂ, ψ ≠ 0 ∧ hamiltonian L α *ᵥ ψ = (E : ℂ) • ψ := h
  obtain ⟨hp', ψ', hψ', he'⟩ : (hamiltonian L α - (E' : ℂ) • (1 : Register L)).PosSemidef ∧
      ∃ ψ : Bits L → ℂ, ψ ≠ 0 ∧ hamiltonian L α *ᵥ ψ = (E' : ℂ) • ψ := h'
  exact le_antisymm (eigen_ge hp hψ' he') (eigen_ge hp' hψ he)

/-- Any critical coupling with the phase structure of `kitaevSupersymmetry`
is at most `1/2`: at `α = 1/2` every ground energy is `0`. -/
theorem critical_le_half (αc : ℝ)
    (h : ∀ α : ℝ, α ∈ Icc 0 (1 / 2 : ℝ) →
      ∃ E : ℕ → ℝ, ∃ e : ℝ, (∀ n, ground (n + 3) α (E n)) ∧
        Tendsto (fun n => E n / ((n + 3 : ℕ) : ℝ)) atTop (𝓝 e) ∧
        (α < αc → 0 < e) ∧ (αc ≤ α → e = 0)) :
    αc ≤ 1 / 2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨E, e, hE, lim, pos, -⟩ := h (1 / 2) ⟨by norm_num, le_rfl⟩
  have hE0 : ∀ n, E n = 0 := fun n => ground_unique (hE n) (ground_half' n)
  have hf : (fun n => E n / ((n + 3 : ℕ) : ℝ)) = fun _ => (0 : ℝ) := by
    funext n
    rw [hE0, zero_div]
  rw [hf] at lim
  have he : e = 0 := tendsto_nhds_unique lim tendsto_const_nhds
  have := pos hlt
  linarith

/-! ## The sharp bound `K ≥ -2 cot(π/2L)`

`K` is quadratic in the Majoranas: `K = i Σₖⱼ Mₖⱼ bₖcⱼ` with
`Mₖⱼ = [k = j+1] - [k = j]` (`hop_eq`). With `θₙ = 2πn/L` and
`wₙ = (2/L) sin(nπ/L) ≥ 0`, the singular value decomposition of `M`,
`Σₙ wₙ sin(θₙ(k - j - ½)) = Mₖⱼ` (`fourier`), gives the sum of squares
`K + 2 cot(π/2L) = Σₙ (wₙ/2)(DₙᴴDₙ + EₙᴴEₙ)` (`cert`), where
`Dₙ = Σₖ sin(θₙ(k-½)) bₖ + i Σⱼ cos(θₙ j) cⱼ` and
`Eₙ = -Σₖ cos(θₙ(k-½)) bₖ + i Σⱼ sin(θₙ j) cⱼ`. -/

theorem c_anticomm (j k : Fin L) :
    c j * c k + c k * c j = if j = k then (2 : ℂ) • (1 : Register L) else 0 := by
  by_cases h : j = k
  · subst h; rw [ite_eq_left rfl, c_sq, two_smul]
  · rw [ite_eq_right h, c_anti h, neg_add_cancel]

/-- `B(u) = Σₖ uₖ bₖ` for a real vector `u`. -/
def bComb (u : Fin L → ℝ) : Register L := ∑ k, (u k : ℂ) • b k

/-- `C(v) = Σⱼ vⱼ cⱼ` for a real vector `v`. -/
def cComb (v : Fin L → ℝ) : Register L := ∑ j, (v j : ℂ) • c j

/-- `Σₖⱼ Nₖⱼ bₖcⱼ` for a real matrix `N`. -/
def bcForm (N : Fin L → Fin L → ℝ) : Register L := ∑ k, ∑ j, (N k j : ℂ) • (b k * c j)

theorem bcForm_add (N N' : Fin L → Fin L → ℝ) :
    bcForm (fun k j => N k j + N' k j) = bcForm N + bcForm N' := by
  simp only [bcForm, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]

theorem bcForm_smul (r : ℝ) (N : Fin L → Fin L → ℝ) :
    bcForm (fun k j => r * N k j) = (r : ℂ) • bcForm N := by
  simp only [bcForm, Complex.ofReal_mul, mul_smul, Finset.smul_sum]

theorem bcForm_sum {ι : Type*} (s : Finset ι) (N : ι → Fin L → Fin L → ℝ) :
    bcForm (fun k j => ∑ n ∈ s, N n k j) = ∑ n ∈ s, bcForm (N n) := by
  simp only [bcForm, Complex.ofReal_sum, Finset.sum_smul]
  calc ∑ k, ∑ j, ∑ n ∈ s, (N n k j : ℂ) • (b k * c j)
      = ∑ k, ∑ n ∈ s, ∑ j, (N n k j : ℂ) • (b k * c j) :=
        Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
    _ = ∑ n ∈ s, ∑ k, ∑ j, (N n k j : ℂ) • (b k * c j) := Finset.sum_comm

theorem bcForm_wsum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (N : ι → Fin L → Fin L → ℝ) :
    ∑ n ∈ s, (w n : ℂ) • bcForm (N n) = bcForm (fun k j => ∑ n ∈ s, w n * N n k j) := by
  rw [bcForm_sum]
  exact Finset.sum_congr rfl (fun n _ => (bcForm_smul (w n) (N n)).symm)

theorem bComb_herm (u : Fin L → ℝ) : (bComb u)ᴴ = bComb u := by
  simp only [bComb, conjTranspose_sum, conjTranspose_smul, b_herm, Complex.star_def,
    Complex.conj_ofReal]

theorem cComb_herm (v : Fin L → ℝ) : (cComb v)ᴴ = cComb v := by
  simp only [cComb, conjTranspose_sum, conjTranspose_smul, c_herm, Complex.star_def,
    Complex.conj_ofReal]

theorem bComb_sq (u : Fin L → ℝ) :
    bComb u * bComb u = ((∑ k, u k ^ 2 : ℝ) : ℂ) • (1 : Register L) := by
  rw [bComb, family_sq _ b b_anticomm]
  push_cast
  simp only [sq]

theorem cComb_sq (v : Fin L → ℝ) :
    cComb v * cComb v = ((∑ j, v j ^ 2 : ℝ) : ℂ) • (1 : Register L) := by
  rw [cComb, family_sq _ c c_anticomm]
  push_cast
  simp only [sq]

theorem bComb_cComb (u v : Fin L → ℝ) : bComb u * cComb v = bcForm (fun k j => u k * v j) := by
  rw [bComb, cComb, Finset.sum_mul_sum]
  simp only [bcForm, smul_mul_smul_comm, Complex.ofReal_mul]

theorem cComb_bComb (u v : Fin L → ℝ) : cComb v * bComb u = -(bComb u * cComb v) := by
  rw [bComb_cComb, bComb, cComb, Finset.sum_mul_sum, Finset.sum_comm]
  simp only [bcForm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [smul_mul_smul_comm, cb_anti]
  push_cast
  module

/-- `(B(u) + iC(v))ᴴ(B(u) + iC(v)) = |u|² + |v|² + 2i Σₖⱼ uₖvⱼ bₖcⱼ`. -/
theorem pair_sq (u v : Fin L → ℝ) :
    (bComb u + Complex.I • cComb v)ᴴ * (bComb u + Complex.I • cComb v) =
      ((∑ k, u k ^ 2 + ∑ j, v j ^ 2 : ℝ) : ℂ) • (1 : Register L) +
        (2 * Complex.I) • bcForm (fun k j => u k * v j) := by
  rw [conjTranspose_add, conjTranspose_smul, bComb_herm, cComb_herm, Complex.star_def,
    Complex.conj_I]
  have e : (bComb u + (-Complex.I) • cComb v) * (bComb u + Complex.I • cComb v) =
      bComb u * bComb u + Complex.I • (bComb u * cComb v) +
        (-Complex.I) • (cComb v * bComb u) + ((-Complex.I) * Complex.I) • (cComb v * cComb v) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  rw [e, neg_mul, Complex.I_mul_I, neg_neg, one_smul, cComb_bComb, bComb_sq, cComb_sq,
    bComb_cComb]
  push_cast
  module

theorem hop_eq [NeZero L] :
    hop L = Complex.I •
      bcForm (fun k j => (if k = j + 1 then 1 else 0) - (if k = j then 1 else 0)) := by
  have hc : ∀ (p : Prop) [Decidable p],
      ((if p then (1 : ℝ) else 0 : ℝ) : ℂ) = if p then 1 else 0 := by
    intro p _
    split_ifs <;> simp
  rw [hop, bcForm]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.smul_sum, hopTerm]
  congr 1
  simp only [Complex.ofReal_sub, hc, sub_smul, ite_smul, one_smul, zero_smul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_mul]

/-! ### Trigonometric sums -/

/-- `2 sin(x/2) Σ_{n<N} cos(nx) = sin((N - ½)x) + sin(x/2)`. -/
theorem telescope_cos (x : ℝ) : ∀ N : ℕ,
    2 * Real.sin (x / 2) * ∑ n ∈ Finset.range N, Real.cos (n * x) =
      Real.sin (((N : ℝ) - 1 / 2) * x) + Real.sin (x / 2)
  | 0 => by
    rw [Finset.sum_range_zero, mul_zero, Nat.cast_zero,
      show ((0 : ℝ) - 1 / 2) * x = -(x / 2) by ring, Real.sin_neg, neg_add_cancel]
  | N + 1 => by
    rw [Finset.sum_range_succ, mul_add, telescope_cos x N, Nat.cast_add, Nat.cast_one,
      show ((N : ℝ) + 1 - 1 / 2) * x = N * x + x / 2 by ring,
      show ((N : ℝ) - 1 / 2) * x = N * x - x / 2 by ring, Real.sin_add, Real.sin_sub]
    ring

/-- `2 sin(y/2) Σ_{n<N} sin(ny) = cos(y/2) - cos((N - ½)y)`. -/
theorem telescope_sin (y : ℝ) : ∀ N : ℕ,
    2 * Real.sin (y / 2) * ∑ n ∈ Finset.range N, Real.sin (n * y) =
      Real.cos (y / 2) - Real.cos (((N : ℝ) - 1 / 2) * y)
  | 0 => by
    rw [Finset.sum_range_zero, mul_zero, Nat.cast_zero,
      show ((0 : ℝ) - 1 / 2) * y = -(y / 2) by ring, Real.cos_neg, sub_self]
  | N + 1 => by
    rw [Finset.sum_range_succ, mul_add, telescope_sin y N, Nat.cast_add, Nat.cast_one,
      show ((N : ℝ) + 1 - 1 / 2) * y = N * y + y / 2 by ring,
      show ((N : ℝ) - 1 / 2) * y = N * y - y / 2 by ring, Real.cos_add, Real.cos_sub]
    ring

/-- `Σ_{n<L} cos(2πnt/L)`. -/
def cosSum (L : ℕ) (t : ℝ) : ℝ := ∑ n ∈ Finset.range L, Real.cos (n * (2 * π * t / L))

theorem cosSum_zero (L : ℕ) : cosSum L 0 = L := by
  simp [cosSum]

theorem cosSum_self (hL : 0 < L) : cosSum L L = L := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : ∀ n ∈ Finset.range L, Real.cos (n * (2 * π * L / L)) = 1 := by
    intro n _
    rw [mul_div_assoc, div_self hL0, mul_one, Real.cos_nat_mul_two_pi]
  rw [cosSum, Finset.sum_congr rfl h]
  simp

/-- For an integer `0 < |t| < L` the sum `Σ_{n<L} cos(2πnt/L)` vanishes. -/
theorem cosSum_int (hL : 0 < L) (t : ℤ) (h0 : t ≠ 0) (h1 : -(L : ℤ) < t) (h2 : t < L) :
    cosSum L t = 0 := by
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hL0 : (L : ℝ) ≠ 0 := hLr.ne'
  have ht1 : -(L : ℝ) < t := by exact_mod_cast h1
  have ht2 : (t : ℝ) < L := by exact_mod_cast h2
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast h0
  have hb1 : -π < π * t / L := by
    rw [lt_div_iff₀ hLr]
    nlinarith [Real.pi_pos]
  have hb2 : π * t / L < π := by
    rw [div_lt_iff₀ hLr]
    nlinarith [Real.pi_pos]
  have hs : Real.sin (π * t / L) ≠ 0 := by
    rw [Ne, Real.sin_eq_zero_iff_of_lt_of_lt hb1 hb2]
    intro h
    rcases mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hL0) with h' | h'
    · exact Real.pi_ne_zero h'
    · exact ht0 h'
  have h := telescope_cos (2 * π * t / L) L
  have e1 : 2 * π * (t : ℝ) / L / 2 = π * t / L := by ring
  have e2 : ((L : ℝ) - 1 / 2) * (2 * π * t / L) = t * (2 * π) - π * t / L := by
    have : (L : ℝ) * (2 * π * t / L) = 2 * π * t := by field_simp
    linear_combination this
  rw [e1, e2, Real.sin_int_mul_two_pi_sub, neg_add_cancel] at h
  have h' : 2 * Real.sin (π * t / L) * cosSum L t = 0 := h
  rcases mul_eq_zero.mp h' with h'' | h''
  · exact absurd (by linarith : Real.sin (π * t / L) = 0) hs
  · exact h''

/-- The angle `θₙ = 2πn/L` of the `n`-th Fourier mode. -/
def modeAngle (L n : ℕ) : ℝ := n * (2 * π / L)

/-- The weight `wₙ = (2/L) sin(nπ/L)` of the `n`-th Fourier mode. -/
def modeWeight (L n : ℕ) : ℝ := 2 / L * Real.sin (n * (π / L))

theorem modeWeight_sum (a : ℝ) :
    ∑ n ∈ Finset.range L, modeWeight L n * Real.sin (modeAngle L n * (a - 1 / 2)) =
      (cosSum L (1 - a) - cosSum L a) / L := by
  simp only [cosSum]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [modeWeight, modeAngle,
    show (n : ℝ) * (2 * π * (1 - a) / L) = n * (π / L) - n * (2 * π / L) * (a - 1 / 2) by ring,
    show (n : ℝ) * (2 * π * a / L) = n * (π / L) + n * (2 * π / L) * (a - 1 / 2) by ring,
    Real.cos_sub, Real.cos_add]
  ring

theorem val_succ [NeZero L] (hL : 2 ≤ L) (j : Fin L) :
    (j + 1).val = if j.val + 1 < L then j.val + 1 else 0 := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < L by omega)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show j.val + 1 = L by omega, Nat.mod_self]

/-- The singular value decomposition of `M`:
`Σₙ wₙ sin(θₙ(k - j - ½)) = [k = j+1] - [k = j]`. -/
theorem fourier [NeZero L] (hL : 2 ≤ L) (k j : Fin L) :
    ∑ n ∈ Finset.range L,
        modeWeight L n * Real.sin (modeAngle L n * ((k.val : ℝ) - j.val - 1 / 2)) =
      (if k = j + 1 then 1 else 0) - (if k = j then 1 else 0) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk := k.isLt
  have hj := j.isLt
  have hs := val_succ hL j
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t = (k.val : ℤ) - j.val := ⟨_, rfl⟩
  have e1 : (k.val : ℝ) - j.val = ((t : ℤ) : ℝ) := by
    rw [ht, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  have e2 : 1 - ((k.val : ℝ) - j.val) = ((1 - t : ℤ) : ℝ) := by
    rw [ht, Int.cast_sub, Int.cast_one, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  have c1 : cosSum L ((k.val : ℝ) - j.val) = if k = j then (L : ℝ) else 0 := by
    rw [e1]
    by_cases h : k = j
    · have h0 : t = 0 := by rw [ht, h, sub_self]
      rw [ite_eq_left h, h0, Int.cast_zero, cosSum_zero]
    · rw [ite_eq_right h]
      refine cosSum_int (by omega) t ?_ (by omega) (by omega)
      intro h'
      exact h (Fin.ext (by omega))
  have c2 : cosSum L (1 - ((k.val : ℝ) - j.val)) = if k = j + 1 then (L : ℝ) else 0 := by
    rw [e2]
    by_cases h : k = j + 1
    · rw [ite_eq_left h]
      have hv : k.val = (j + 1).val := congrArg Fin.val h
      rw [hs] at hv
      split_ifs at hv with h3
      · rw [show 1 - t = 0 by omega, Int.cast_zero, cosSum_zero]
      · rw [show 1 - t = (L : ℤ) by omega, Int.cast_natCast, cosSum_self (by omega)]
    · rw [ite_eq_right h]
      have hv : k.val ≠ (j + 1).val := fun e => h (Fin.ext e)
      rw [hs] at hv
      refine cosSum_int (by omega) (1 - t) ?_ (by omega) ?_ <;> split_ifs at hv <;> omega
  rw [modeWeight_sum, c1, c2]
  split_ifs <;> simp [hL0]

/-! ### The sum of squares -/

/-- The cosine mode `Dₙ`. -/
def modeCos (L n : ℕ) : Register L :=
  bComb (fun k => Real.sin (modeAngle L n * ((k.val : ℝ) - 1 / 2))) +
    Complex.I • cComb (fun j => Real.cos (modeAngle L n * j.val))

/-- The sine mode `Eₙ`. -/
def modeSin (L n : ℕ) : Register L :=
  bComb (fun k => -Real.cos (modeAngle L n * ((k.val : ℝ) - 1 / 2))) +
    Complex.I • cComb (fun j => Real.sin (modeAngle L n * j.val))

theorem mode_norm (θ : ℝ) :
    (∑ k : Fin L, Real.sin (θ * ((k.val : ℝ) - 1 / 2)) ^ 2 +
        ∑ j : Fin L, Real.cos (θ * j.val) ^ 2) +
      (∑ k : Fin L, (-Real.cos (θ * ((k.val : ℝ) - 1 / 2))) ^ 2 +
        ∑ j : Fin L, Real.sin (θ * j.val) ^ 2) = 2 * L := by
  have h : ∀ x : ℝ, Real.sin x ^ 2 + (-Real.cos x) ^ 2 = 1 := fun x => by
    rw [neg_sq, Real.sin_sq_add_cos_sq]
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [h, Real.cos_sq_add_sin_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  ring

theorem mode_sq (n : ℕ) :
    (modeCos L n)ᴴ * modeCos L n + (modeSin L n)ᴴ * modeSin L n =
      ((2 * L : ℝ) : ℂ) • (1 : Register L) + (2 * Complex.I) •
        bcForm (fun k j => Real.sin (modeAngle L n * ((k.val : ℝ) - j.val - 1 / 2))) := by
  have hq : bcForm (fun (k j : Fin L) => Real.sin (modeAngle L n * ((k.val : ℝ) - 1 / 2)) *
        Real.cos (modeAngle L n * j.val)) +
      bcForm (fun (k j : Fin L) => -Real.cos (modeAngle L n * ((k.val : ℝ) - 1 / 2)) *
        Real.sin (modeAngle L n * j.val)) =
      bcForm (fun (k j : Fin L) => Real.sin (modeAngle L n * ((k.val : ℝ) - j.val - 1 / 2))) := by
    rw [← bcForm_add]
    congr 1
    funext k j
    rw [show modeAngle L n * ((k.val : ℝ) - j.val - 1 / 2) =
      modeAngle L n * ((k.val : ℝ) - 1 / 2) - modeAngle L n * j.val by ring, Real.sin_sub]
    ring
  rw [modeCos, modeSin, pair_sq, pair_sq, ← hq, ← mode_norm (modeAngle L n)]
  simp only [Complex.ofReal_add]
  module

/-- The sum of squares `Σₙ (wₙ/2)(DₙᴴDₙ + EₙᴴEₙ) = K + L Σₙ wₙ`. -/
theorem cert [NeZero L] (hL : 2 ≤ L) :
    ∑ n : Fin L, ((modeWeight L n / 2 : ℝ) : ℂ) •
        ((modeCos L n)ᴴ * modeCos L n + (modeSin L n)ᴴ * modeSin L n) =
      hop L + ((L * ∑ n : Fin L, modeWeight L n : ℝ) : ℂ) • (1 : Register L) := by
  have h1 : ∀ n : Fin L, ((modeWeight L n / 2 : ℝ) : ℂ) •
      ((modeCos L n)ᴴ * modeCos L n + (modeSin L n)ᴴ * modeSin L n) =
      ((modeWeight L n * L : ℝ) : ℂ) • (1 : Register L) + Complex.I • (((modeWeight L n : ℝ) : ℂ) •
        bcForm (fun (k j : Fin L) =>
          Real.sin (modeAngle L n * ((k.val : ℝ) - j.val - 1 / 2)))) := by
    intro n
    rw [mode_sq]
    push_cast
    module
  have h2 : ∑ n : Fin L, ((modeWeight L n : ℝ) : ℂ) •
      bcForm (fun (k j : Fin L) => Real.sin (modeAngle L n * ((k.val : ℝ) - j.val - 1 / 2))) =
      bcForm (fun (k j : Fin L) => (if k = j + 1 then 1 else 0) - (if k = j then 1 else 0)) := by
    rw [bcForm_wsum]
    congr 1
    funext k j
    rw [← fourier hL k j]
    exact Fin.sum_univ_eq_sum_range
      (fun n => modeWeight L n * Real.sin (modeAngle L n * ((k.val : ℝ) - j.val - 1 / 2))) L
  rw [Finset.sum_congr rfl (fun n _ => h1 n), Finset.sum_add_distrib, ← Finset.smul_sum, h2,
    ← hop_eq, ← Finset.sum_smul]
  push_cast
  rw [← Finset.sum_mul]
  module

theorem modeWeight_nonneg {n : ℕ} (hn : n < L) : 0 ≤ modeWeight L n := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hnL : (n : ℝ) ≤ L := by exact_mod_cast hn.le
  rw [modeWeight]
  refine mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
  rw [mul_div_assoc', div_le_iff₀ hL]
  nlinarith [Real.pi_pos]

theorem hop_cert_psd [NeZero L] (hL : 2 ≤ L) :
    (hop L + ((L * ∑ n : Fin L, modeWeight L n : ℝ) : ℂ) • (1 : Register L)).PosSemidef := by
  rw [← cert hL]
  refine posSemidef_sum _ (fun n _ => ?_)
  exact ((posSemidef_conjTranspose_mul_self _).add (posSemidef_conjTranspose_mul_self _)).smul
    (Complex.zero_le_real.mpr (div_nonneg (modeWeight_nonneg n.isLt) (by norm_num)))

/-- `L Σₙ wₙ = 2 Σ_{n<L} sin(nπ/L) = 2 cot(π/2L)`. -/
theorem modeWeight_total [NeZero L] (hL : 2 ≤ L) :
    (L : ℝ) * ∑ n : Fin L, modeWeight L n = 2 * Real.cot (π / (2 * L)) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hsin : 0 < Real.sin (π / (2 * L)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith))
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  have h := telescope_sin (π / L) L
  have e1 : π / L / 2 = π / (2 * L) := by ring
  have e2 : ((L : ℝ) - 1 / 2) * (π / L) = π - π / (2 * L) := by
    have : (L : ℝ) * (π / L) = π := by field_simp
    linear_combination this
  rw [e1, e2, Real.cos_pi_sub] at h
  have hS : ∑ n ∈ Finset.range L, Real.sin (n * (π / L)) =
      Real.cos (π / (2 * L)) / Real.sin (π / (2 * L)) := by
    rw [eq_div_iff hsin.ne']
    linarith
  have h2 : (L : ℝ) * (2 / L) = 2 := by field_simp
  rw [Fin.sum_univ_eq_sum_range (modeWeight L) L, Real.cot_eq_cos_div_sin, ← hS]
  simp only [modeWeight]
  rw [← Finset.mul_sum, ← mul_assoc, h2]

theorem cot_le_inv {x : ℝ} (h0 : 0 < x) (h1 : x < π / 2) : Real.cot x ≤ 1 / x := by
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have ht := Real.le_tan h0.le h1
  rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
  rw [Real.cot_eq_cos_div_sin, div_le_div_iff₀ hs h0]
  linarith

theorem cot_bound [NeZero L] (hL : 2 ≤ L) : 2 * Real.cot (π / (2 * L)) ≤ 4 * L / π := by
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hx0 : 0 < π / (2 * L) := div_pos Real.pi_pos (by linarith)
  have hx1 : π / (2 * L) < π / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [Real.pi_pos]
  have h := cot_le_inv hx0 hx1
  rw [one_div_div] at h
  calc 2 * Real.cot (π / (2 * L)) ≤ 2 * (2 * L / π) := by linarith
    _ = 4 * L / π := by ring

/-- `K ≥ -2 cot(π/2L)`. (This is the free-fermion ground energy of `K`, so the
bound is sharp; sharpness is checked numerically, not proved here.) -/
theorem hop_cot_psd [NeZero L] (hL : 2 ≤ L) :
    (hop L + ((2 * Real.cot (π / (2 * L)) : ℝ) : ℂ) • (1 : Register L)).PosSemidef := by
  rw [← modeWeight_total hL]
  exact hop_cert_psd hL

/-- `K ≥ -4L/π`. -/
theorem hop_four_psd [NeZero L] (hL : 2 ≤ L) :
    (hop L + ((4 * L / π : ℝ) : ℂ) • (1 : Register L)).PosSemidef := by
  have e : hop L + ((4 * L / π : ℝ) : ℂ) • (1 : Register L) =
      (hop L + ((2 * Real.cot (π / (2 * L)) : ℝ) : ℂ) • (1 : Register L)) +
        ((4 * L / π - 2 * Real.cot (π / (2 * L)) : ℝ) : ℂ) • (1 : Register L) := by
    rw [add_assoc, ← add_smul, ← Complex.ofReal_add]
    congr 3
    ring
  rw [e]
  exact (hop_cot_psd hL).add (PosSemidef.one.smul
    (Complex.zero_le_real.mpr (by linarith [cot_bound (L := L) hL])))

/-! ## The sharp ground-energy bounds -/

/-- **T3.** For `0 ≤ α ≤ π/(π+4)` the ground energy is at least `(L/2)(1 - α(1+4/π))²`. -/
theorem ground_ge_pi [NeZero L] (hL : 2 ≤ L) {α E : ℝ} (hα : 0 ≤ α)
    (hs : α * (1 + 4 / π) ≤ 1) (hg : ground L α E) :
    (L / 2 : ℝ) * (1 - α * (1 + 4 / π)) ^ 2 ≤ E := by
  have h := ground_ge_of_hop hL hα (s := 1 - α * (1 + 4 / π)) (by linarith) (hop_four_psd hL) hg
  calc (L / 2 : ℝ) * (1 - α * (1 + 4 / π)) ^ 2 =
      (1 - α * (1 + 4 / π)) * ((1 - α) * L - α * (4 * L / π)) -
        (1 - α * (1 + 4 / π)) ^ 2 * L / 2 := by ring
    _ ≤ E := h

/-- **T3**, exact free-fermion form: whenever `2α cot(π/2L) ≤ (1-α)L`, the ground
energy is at least `((1-α)L - 2α cot(π/2L))² / (2L)`. -/
theorem ground_ge_cot [NeZero L] (hL : 2 ≤ L) {α E : ℝ} (hα : 0 ≤ α)
    (hs : 2 * α * Real.cot (π / (2 * L)) ≤ (1 - α) * L) (hg : ground L α E) :
    ((1 - α) * L - 2 * α * Real.cot (π / (2 * L))) ^ 2 / (2 * L) ≤ E := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  set κ := 2 * Real.cot (π / (2 * L)) with hκ
  have h := ground_ge_of_hop hL hα (s := ((1 - α) * L - α * κ) / L)
    (div_nonneg (by linarith) hL0.le) (hop_cot_psd hL) hg
  calc ((1 - α) * L - 2 * α * Real.cot (π / (2 * L))) ^ 2 / (2 * L) =
      ((1 - α) * L - α * κ) / L * ((1 - α) * L - α * κ) -
        (((1 - α) * L - α * κ) / L) ^ 2 * L / 2 := by
        rw [hκ]
        field_simp
        ring
    _ ≤ E := h

/-- Sannomiya's published bound (arXiv 2401.07419, eqs. 4.8–4.9, in these units)
is the member `s = 1 - 2α` of the same family. -/
theorem ground_ge_sannomiya [NeZero L] (hL : 2 ≤ L) {α E : ℝ} (hα : 0 ≤ α) (hα2 : α ≤ 1 / 2)
    (hg : ground L α E) :
    (1 - 2 * α) / 2 * (L - 4 * α * Real.cot (π / (2 * L))) ≤ E := by
  have h := ground_ge_of_hop hL hα (s := 1 - 2 * α) (by linarith) (hop_cot_psd hL) hg
  calc (1 - 2 * α) / 2 * (L - 4 * α * Real.cot (π / (2 * L))) =
      (1 - 2 * α) * ((1 - α) * L - α * (2 * Real.cot (π / (2 * L)))) -
        (1 - 2 * α) ^ 2 * L / 2 := by ring
    _ ≤ E := h

/-- The bound of `ground_ge_cot` exceeds Sannomiya's by `α²(L - 2c)²/(2L) ≥ 0`. -/
theorem sannomiya_le_cot (L c α : ℝ) (hL : 0 < L) :
    (1 - 2 * α) / 2 * (L - 4 * α * c) ≤ ((1 - α) * L - 2 * α * c) ^ 2 / (2 * L) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (α * (L - 2 * c))]

/-- The energy density is at least `(1 - α(1+4/π))²/2`. -/
theorem density_ge_pi {α : ℝ} (hα : 0 ≤ α) (hs : α * (1 + 4 / π) ≤ 1) {E : ℕ → ℝ} {e : ℝ}
    (hE : ∀ n, ground (n + 3) α (E n))
    (lim : Tendsto (fun n => E n / ((n + 3 : ℕ) : ℝ)) atTop (𝓝 e)) :
    (1 - α * (1 + 4 / π)) ^ 2 / 2 ≤ e := by
  refine density_of (fun n => ?_) lim
  have h := ground_ge_pi (L := n + 3) (by omega) hα hs (hE n)
  linarith

/-- Any critical coupling with the phase structure of `kitaevSupersymmetry`
is at least `π/(π+4) = 0.4399…`. -/
theorem critical_ge_pi (αc : ℝ)
    (h : ∀ α : ℝ, α ∈ Icc 0 (1 / 2 : ℝ) →
      ∃ E : ℕ → ℝ, ∃ e : ℝ, (∀ n, ground (n + 3) α (E n)) ∧
        Tendsto (fun n => E n / ((n + 3 : ℕ) : ℝ)) atTop (𝓝 e) ∧
        (α < αc → 0 < e) ∧ (αc ≤ α → e = 0)) :
    π / (π + 4) ≤ αc := by
  have hπ := Real.pi_pos
  have hπ0 : π ≠ 0 := Real.pi_ne_zero
  refine critical_of (by positivity) ?_ ?_ αc h
  · rw [div_le_iff₀ (by positivity)]
    linarith [Real.pi_le_four]
  · intro α hα hlt E e hE lim
    have h1 : α * (π + 4) < π := (lt_div_iff₀ (by positivity)).mp hlt
    have h2 : α * (1 + 4 / π) < 1 := by
      have e : α * (1 + 4 / π) = α * (π + 4) / π := by
        rw [mul_div_assoc, add_div, div_self hπ0]
      rw [e, div_lt_one hπ]
      exact h1
    have hd := density_ge_pi hα h2.le hE lim
    have : 0 < (1 - α * (1 + 4 / π)) ^ 2 / 2 := by
      have : 0 < 1 - α * (1 + 4 / π) := by linarith
      positivity
    linarith

/-- The rigorous window: any critical coupling with the phase structure of
`kitaevSupersymmetry` lies in `[π/(π+4), 1/2] = [0.4399…, 0.5]`. -/
theorem critical_window (αc : ℝ)
    (h : ∀ α : ℝ, α ∈ Icc 0 (1 / 2 : ℝ) →
      ∃ E : ℕ → ℝ, ∃ e : ℝ, (∀ n, ground (n + 3) α (E n)) ∧
        Tendsto (fun n => E n / ((n + 3 : ℕ) : ℝ)) atTop (𝓝 e) ∧
        (α < αc → 0 < e) ∧ (αc ≤ α → e = 0)) :
    π / (π + 4) ≤ αc ∧ αc ≤ 1 / 2 :=
  ⟨critical_ge_pi αc h, critical_le_half αc h⟩

/-- Every witness of `kitaevSupersymmetry` lies in `(0.46, 0.47) ∩ [π/(π+4), 1/2]`;
the proven window does not decide the statement. -/
theorem kitaevSupersymmetry_window (h : kitaevSupersymmetry) :
    ∃ αc : ℝ, 46 / 100 < αc ∧ αc < 47 / 100 ∧ π / (π + 4) ≤ αc ∧ αc ≤ 1 / 2 := by
  obtain ⟨αc, h1, h2, h3⟩ := h
  exact ⟨αc, h1, h2, critical_window αc h3⟩

end
end Theory.KitaevBound
