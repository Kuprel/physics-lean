import math.PauliMoments

/-!
# Purity and the second moment of a Pauli orbit

The purity calculation uses a two-copy tensor identity. We transport
it through an encoding and derive the logical identity from permutations
of a finite ensemble. The four-copy test acts on the tested subsystem.
-/

noncomputable section
namespace Theory.PauliMoments

open Matrix

variable {I J G X : Type*} [Fintype I] [Fintype J] [Fintype G] [Fintype X]

def left (M : Matrix (I × J) (I × J) ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => ∑ a, M (i, a) (j, a)

def right (M : Matrix (I × J) (I × J) ℂ) : Matrix J J ℂ :=
  Matrix.of fun a b => ∑ i, M (i, a) (i, b)

def purity (M : Matrix I I ℂ) : ℂ := (M * M).trace

def Second (D : ℕ) (ρ : Matrix I I ℂ) (p : X → ℝ) (σ : X → Matrix I I ℂ) : Prop :=
  ∀ i j k l, ∑ x, (p x : ℂ) * (σ x i j * σ x k l) =
    (D / (D + 1 : ℂ)) * (ρ i j * ρ k l + ρ i l * ρ k j)

theorem purity_left (M : Matrix (I × J) (I × J) ℂ) :
    purity (left M) = ∑ i : I × J, ∑ j : I × J, M i (j.1, i.2) * M j (i.1, j.2) := by
  simp only [purity, left, trace, diag_apply, Matrix.mul_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem purity_right (M : Matrix (I × J) (I × J) ℂ) :
    purity (right M) = ∑ i : I × J, ∑ j : I × J, M i (i.1, j.2) * M j (j.1, i.2) := by
  simp only [purity, right, trace, diag_apply, Matrix.mul_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  conv_lhs =>
    arg 2
    ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem Second.mean_purity {D : ℕ} {ρ : Matrix (I × J) (I × J) ℂ} {p : X → ℝ}
    {σ : X → Matrix (I × J) (I × J) ℂ} (h : Second D ρ p σ) :
    ∑ x, (p x : ℂ) * purity (left (σ x)) =
      (D / (D + 1 : ℂ)) * (purity (left ρ) + purity (right ρ)) := by
  simp only [purity_left, purity_right, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => h i (j.1, i.2) j (i.1, j.2)

variable [DecidableEq I]

/-- The four-copy score divided by the dimension of the tested subsystem.
The observable on the full state acts trivially on the other subsystem. -/
def score (P : Frame I G) (p : X → ℝ) (σ : X → Matrix (I × J) (I × J) ℂ) : ℂ :=
  (Fintype.card I : ℂ)⁻¹ * ∑ x, (p x : ℂ) * (P.test * fourth (left (σ x))).trace

theorem score_eq [Nonempty I] (P : Frame I G) (p : X → ℝ)
    (σ : X → Matrix (I × J) (I × J) ℂ) (hs : ∀ x, P.Discrete (left (σ x))) :
    score P p σ = ∑ x, (p x : ℂ) * purity (left (σ x)) := by
  rw [score, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [P.readout _ (hs x), purity]
  have : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem benchmark [Nonempty I] (P : Frame I G) {D : ℕ} {ρ : Matrix (I × J) (I × J) ℂ}
    {p : X → ℝ} {σ : X → Matrix (I × J) (I × J) ℂ}
    (hs : ∀ x, P.Discrete (left (σ x))) (h : Second D ρ p σ) :
    score P p σ = (D / (D + 1 : ℂ)) * (purity (left ρ) + purity (right ρ)) := by
  exact (score_eq P p σ hs).trans h.mean_purity

end Theory.PauliMoments

namespace Theory.PauliMoments

open Matrix
open scoped Kronecker

variable {I J K X : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype X]

omit [Fintype J] in
/-- Apply the two copies of the code matrix on the left. -/
private theorem second_left {D : ℕ} {ρ : Matrix I I ℂ} {p : X → ℝ}
    {σ : X → Matrix I I ℂ} (h : Second D ρ p σ) (V : Matrix J I ℂ) (u v : J) (j l : I) :
    ∑ x, (p x : ℂ) * ((V * σ x) u j * (V * σ x) v l) =
      (D / (D + 1 : ℂ)) * ((V * ρ) u j * (V * ρ) v l + (V * ρ) u l * (V * ρ) v j) := by
  simp only [Matrix.mul_apply, Finset.sum_mul_sum]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = (V u i * V v k) * ∑ x, (p x : ℂ) * (σ x i j * σ x k l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by rw [h i j k l]; ring

omit [Fintype J] in
/-- In particular the identity for a maximally mixed logical input
gives the identity on a normalised stabilizer code projector. -/
theorem Second.encode {D : ℕ} {ρ : Matrix I I ℂ} {p : X → ℝ}
    {σ : X → Matrix I I ℂ} (h : Second D ρ p σ) (V : Matrix J I ℂ) :
    Second D (V * ρ * Vᴴ) p (fun x => V * σ x * Vᴴ) := by
  intro u j v l
  have hp (M : Matrix I I ℂ) (a b : J) :
      (V * M * Vᴴ) a b = ∑ i, (V * M) a i * Vᴴ i b := Matrix.mul_apply
  simp only [hp, Finset.sum_mul_sum]
  conv_rhs =>
    arg 2
    arg 2
    rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = (Vᴴ i j * Vᴴ k l) * ∑ x, (p x : ℂ) * ((V * σ x) u i * (V * σ x) v k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by rw [second_left h V u v i k]; ring

theorem purity_tensor (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    purity (A ⊗ₖ B) = purity A * purity B := by
  rw [purity, ← mul_kronecker_mul, trace_kronecker]
  rfl

theorem purity_encode [DecidableEq I] (M : Matrix I I ℂ) (V : Matrix J I ℂ)
    (hV : Vᴴ * V = 1) : purity (V * M * Vᴴ) = purity M := by
  unfold purity
  calc
    _ = (V * (M * (Vᴴ * V) * M) * Vᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hV, Matrix.mul_one, trace_mul_cycle, hV, Matrix.one_mul]

theorem constant_score {G : Type*} [Fintype G] [Nonempty I] [DecidableEq I]
    (P : Frame I G) (p : X → ℝ) (σ : X → Matrix (I × J) (I × J) ℂ) {t : ℂ}
    (hp : ∑ x, p x = 1) (hs : ∀ x, P.Discrete (left (σ x)))
    (ht : ∀ x, purity (left (σ x)) = t) : score P p σ = t := by
  rw [score_eq P p σ hs]
  simp_rw [ht]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, hp, Complex.ofReal_one, one_mul]

end Theory.PauliMoments

namespace Theory.PauliMoments

open Matrix

variable {I G X : Type*} [Fintype I] [Fintype G] [Fintype X] [DecidableEq I]

def coeff (P : Frame I G) (σ : X → Matrix I I ℂ) (g : G) (x : X) :=
  (P.P g * σ x).trace

def cov (P : Frame I G) (p : X → ℝ) (σ : X → Matrix I I ℂ) (g h : G) :=
  ∑ x, (p x : ℂ) * (coeff P σ g x * coeff P σ h x)

structure Symmetry (P : Frame I G) (e : G) (p : X → ℝ) (σ : X → Matrix I I ℂ) : Prop where
  count : Fintype.card G = Fintype.card I ^ 2
  identity : P.P e = 1
  norm : ∑ x, p x = 1
  unit : ∀ x, (σ x).trace = 1
  pure : ∀ x, purity (σ x) = 1
  flip : ∀ g h, g ≠ h → ∃ f : X ≃ X, (∀ x, p (f x) = p x) ∧
    ∀ x, coeff P σ g (f x) * coeff P σ h (f x) = -(coeff P σ g x * coeff P σ h x)
  trans : ∀ g h, g ≠ e → h ≠ e → ∃ f : X ≃ X, (∀ x, p (f x) = p x) ∧
    ∀ x, coeff P σ g (f x) ^ 2 = coeff P σ h x ^ 2

variable {P : Frame I G} {e : G} {p : X → ℝ} {σ : X → Matrix I I ℂ}

theorem Symmetry.off (h : Symmetry P e p σ) {u v : G} (hne : u ≠ v) :
    cov P p σ u v = 0 := by
  obtain ⟨f, hf, hflip⟩ := h.flip u v hne
  have hneg : cov P p σ u v = -cov P p σ u v := by
    unfold cov
    conv_lhs => rw [← Equiv.sum_comp f]
    simp only [hflip, hf, mul_neg, Finset.sum_neg_distrib]
  linear_combination hneg / 2

theorem Symmetry.zero (h : Symmetry P e p σ) : cov P p σ e e = 1 := by
  simp [cov, coeff, h.identity, h.unit, ← Complex.ofReal_sum, h.norm]

theorem Symmetry.total (h : Symmetry P e p σ) : ∑ g, cov P p σ g g = Fintype.card I := by
  have hsum (x : X) : ∑ g, coeff P σ g x * coeff P σ g x = (Fintype.card I : ℂ) := by
    have he := congrArg (fun A => (A * σ x).trace) (P.expand (σ x))
    have hp : (σ x * σ x).trace = 1 := h.pure x
    simpa only [coeff, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul,
      hp, mul_one] using he
  unfold cov
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hsum]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, h.norm, Complex.ofReal_one, one_mul]

theorem Symmetry.diag (h : Symmetry P e p σ) {g : G} (hg : g ≠ e) :
    cov P p σ g g = 1 / ((Fintype.card I : ℂ) + 1) := by
  classical
  have heq (k : G) : cov P p σ k k =
      cov P p σ g g + if k = e then 1 - cov P p σ g g else 0 := by
    by_cases hk : k = e
    · rw [ite_eq_left hk, hk, h.zero]; ring
    rw [ite_eq_right hk, add_zero]
    obtain ⟨f, hf, ht⟩ := h.trans k g hk hg
    unfold cov
    conv_lhs => rw [← Equiv.sum_comp f]
    simp only [← sq, hf, ht]
  have ht := h.total
  rw [Finset.sum_congr rfl (fun k _ => heq k)] at ht
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, h.count] at ht
  simp only [nsmul_eq_mul, Nat.cast_pow, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ht
  have hc : 1 < Fintype.card G := Fintype.one_lt_card_iff.mpr ⟨g, e, hg⟩
  rw [h.count] at hc
  have hn : Fintype.card I ≠ 1 := by intro hh; simp [hh] at hc
  have hne : (Fintype.card I : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  rw [eq_div_iff (by exact_mod_cast (show Fintype.card I + 1 ≠ 0 by omega))]
  apply mul_left_cancel₀ hne
  linear_combination ht

theorem Frame.expand_pair (P : Frame I G) (p : X → ℝ) (σ : X → Matrix I I ℂ)
    (i j k l : I) :
    (Fintype.card I : ℂ)^2 * (∑ x, (p x : ℂ) * (σ x i j * σ x k l)) =
      ∑ a, ∑ b, cov P p σ a b * (P.P a i j * P.P b k l) := by
  have expand (x : X) (u v : I) :
      (Fintype.card I : ℂ) * σ x u v = ∑ a, coeff P σ a x * P.P a u v := by
    simpa only [coeff, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
      (congrArg (fun M => M u v) (P.expand (σ x))).symm
  have step (x : X) :
      (Fintype.card I : ℂ)^2 * ((p x : ℂ) * (σ x i j * σ x k l)) =
      ∑ a, ∑ b, ((p x : ℂ) * (coeff P σ a x * coeff P σ b x)) * (P.P a i j * P.P b k l) := by
    calc
      _ = (p x : ℂ) * (Fintype.card I * σ x i j * (Fintype.card I * σ x k l)) := by ring
      _ = _ := by
        rw [expand, expand, Finset.sum_mul_sum]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [Finset.mul_sum]
  simp_rw [step]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp only [cov, Finset.sum_mul]

set_option maxHeartbeats 1000000 in
/-- The second moment of the logical states, with maximally mixed background.
Encoding by the logical isometry now uses Second.encode. -/
theorem Symmetry.logical [Nonempty I] (h : Symmetry P e p σ) :
    Second (Fintype.card I) ((Fintype.card I : ℂ)⁻¹ • (1 : Matrix I I ℂ)) p σ := by
  classical
  intro i j k l
  have hd : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hp : (Fintype.card I : ℂ) + 1 ≠ 0 :=
    by exact_mod_cast (show Fintype.card I + 1 ≠ 0 by omega)
  have hcov (a : G) : cov P p σ a a =
      1 / (Fintype.card I + 1 : ℂ) +
        if a = e then Fintype.card I / (Fintype.card I + 1 : ℂ) else 0 := by
    by_cases he : a = e
    · rw [ite_eq_left he, he, h.zero]
      field_simp
      ring
    rw [ite_eq_right he, add_zero, h.diag he]
  have coll (a : G) : ∑ b, cov P p σ a b * (P.P a i j * P.P b k l) =
      cov P p σ a a * (P.P a i j * P.P a k l) := by
    exact Fintype.sum_eq_single a fun b hb => by rw [h.off hb.symm, zero_mul]
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  rw [P.expand_pair]
  simp_rw [coll]
  simp_rw [hcov, add_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, P.complete]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, h.identity,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split_ifs <;> first | tauto | (field_simp <;> ring)

end Theory.PauliMoments
