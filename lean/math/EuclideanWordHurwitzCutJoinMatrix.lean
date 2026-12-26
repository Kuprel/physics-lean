import math.EuclideanWordHurwitzCutJoinSums

/-!
# The cut-and-join identity: operators on colourings

A colouring is a map from the `n` sheets to the `N` colours. This file studies matrices indexed
by colourings, with polynomial entries:

* `Sg ρ`, the permutation matrix of a permutation `ρ` of the sheets: the entry at `(f, g)` is `1`
  if `g = f ∘ ρ` and `0` otherwise;
* `Dg`, the diagonal matrix whose entry at `f` is the monomial `mono f = ∏ₖ x_{f k}`;
* `Ek k a b`, "recolour sheet `k` from `b` to `a`": the entry at `(f, g)` is `1` if `f k = a` and
  `g` is `f` with the colour of `k` changed to `b`, and `0` otherwise;
* `Ea a b = ∑ₖ Ek k a b`, whose entry at `(f, g)` is the number of sheets `k` with `g k = b` such
  that `f` is `g` with the colour of `k` changed to `a`.

It proves the relations between them that the cut-and-join identity needs:

* `Sg_mul`: `Sg ρ * Sg π = Sg (ρ * π)`;
* `Sg_mul_Ea`: `Ea a b` commutes with every `Sg ρ`;
* `Dg_mul_Ea`: `x_b • (Dg * Ea a b) = x_a • (Ea a b * Dg)`;
* `Ea_comm`: `Ea a b * Ea b a - Ea b a * Ea a b = Ea a a - Ea b b`;
* `Ea_same`: `Ea a a` is diagonal, with entry the number of sheets of colour `a`;
* `Ek_mul_same`, `sum_Ek_same`, `sum_Ek_mul_Ek`: for one sheet the `Ek k a b` multiply like matrix
  units and `∑_a Ek k a a = 1`; for two different sheets `∑_{a,b} Ek k a b * Ek l b a` is the
  permutation matrix of the transposition `(k l)`.

The matrices `Sg ρ` and `Ek k a b` have a single entry `1` in some rows and are zero elsewhere
(`rowOp`), so their products are computed by composing the underlying maps of colourings.

Nothing here involves the Vandermonde product or the operator `euler`. The cut-and-join identity
is not proved in this file; it is assembled in `EuclideanWordHurwitzCutJoin`.
-/
namespace Theory.EuclideanWord.Hurwitz.CutJoinProof
noncomputable section
set_option autoImplicit false
open Equiv Finset MvPolynomial

/-- The colourings of `n` sheets with `N` colours. -/
abbrev Col (N n : ℕ) := Fin n → Fin N

/-! ## Matrices with one entry `1` per row -/

/-- The matrix whose row `f` is zero unless `p f`, and then has the single entry `1` in column
`φ f`. -/
def rowOp {N n : ℕ} (p : Col N n → Prop) [DecidablePred p] (φ : Col N n → Col N n) :
    Matrix (Col N n) (Col N n) (Poly N) :=
  fun f g => if p f ∧ g = φ f then 1 else 0

theorem rowOp_apply {N n : ℕ} (p : Col N n → Prop) [DecidablePred p] (φ : Col N n → Col N n)
    (f g : Col N n) : rowOp p φ f g = if p f ∧ g = φ f then 1 else 0 :=
  rfl

/-- Multiplying by `rowOp p φ` on the left moves row `φ f` to row `f`, for the `f` with `p f`. -/
theorem rowOp_mul_apply {N n : ℕ} (p : Col N n → Prop) [DecidablePred p]
    (φ : Col N n → Col N n) (M : Matrix (Col N n) (Col N n) (Poly N)) (f h : Col N n) :
    (rowOp p φ * M) f h = if p f then M (φ f) h else 0 := by
  rw [Matrix.mul_apply]
  by_cases hp : p f
  · rw [ite_eq_left hp, Finset.sum_eq_single (φ f)]
    · have h1 : p f ∧ φ f = φ f := ⟨hp, rfl⟩
      rw [rowOp_apply, ite_eq_left h1, one_mul]
    · intro g _ hg
      have h1 : ¬(p f ∧ g = φ f) := fun h' => hg h'.2
      rw [rowOp_apply, ite_eq_right h1, zero_mul]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · rw [ite_eq_right hp]
    refine Finset.sum_eq_zero fun g _ => ?_
    have h1 : ¬(p f ∧ g = φ f) := fun h' => hp h'.1
    rw [rowOp_apply, ite_eq_right h1, zero_mul]

/-- The product of two such matrices is again one: compose the maps and combine the conditions. -/
theorem rowOp_mul {N n : ℕ} (p q : Col N n → Prop) [DecidablePred p] [DecidablePred q]
    (φ ψ : Col N n → Col N n) :
    rowOp p φ * rowOp q ψ = rowOp (fun f => p f ∧ q (φ f)) (fun f => ψ (φ f)) := by
  ext f h : 1
  rw [rowOp_mul_apply, rowOp_apply, rowOp_apply]
  by_cases hp : p f
  · rw [ite_eq_left hp]
    by_cases hq : q (φ f) ∧ h = ψ (φ f)
    · have h1 : (p f ∧ q (φ f)) ∧ h = ψ (φ f) := ⟨⟨hp, hq.1⟩, hq.2⟩
      rw [ite_eq_left hq, ite_eq_left h1]
    · have h1 : ¬((p f ∧ q (φ f)) ∧ h = ψ (φ f)) := fun h' => hq ⟨h'.1.2, h'.2⟩
      rw [ite_eq_right hq, ite_eq_right h1]
  · have h1 : ¬((p f ∧ q (φ f)) ∧ h = ψ (φ f)) := fun h' => hp h'.1.1
    rw [ite_eq_right hp, ite_eq_right h1]

/-- Two such matrices are equal if the conditions agree and the maps agree where the condition
holds. -/
theorem rowOp_congr {N n : ℕ} {p q : Col N n → Prop} [DecidablePred p] [DecidablePred q]
    {φ ψ : Col N n → Col N n} (h1 : ∀ f, p f ↔ q f) (h2 : ∀ f, p f → φ f = ψ f) :
    rowOp p φ = rowOp q ψ := by
  ext f g : 1
  rw [rowOp_apply, rowOp_apply]
  by_cases hp : p f
  · have hq : q f := (h1 f).mp hp
    rw [h2 f hp]
    by_cases hg : g = ψ f
    · have h3 : p f ∧ g = ψ f := ⟨hp, hg⟩
      have h4 : q f ∧ g = ψ f := ⟨hq, hg⟩
      rw [ite_eq_left h3, ite_eq_left h4]
    · have h3 : ¬(p f ∧ g = ψ f) := fun h' => hg h'.2
      have h4 : ¬(q f ∧ g = ψ f) := fun h' => hg h'.2
      rw [ite_eq_right h3, ite_eq_right h4]
  · have h3 : ¬(p f ∧ g = φ f) := fun h' => hp h'.1
    have h4 : ¬(q f ∧ g = ψ f) := fun h' => hp ((h1 f).mpr h'.1)
    rw [ite_eq_right h3, ite_eq_right h4]

/-! ## The operators -/

/-- The permutation matrix of a permutation `ρ` of the sheets: the entry at `(f, g)` is `1` if
`g = f ∘ ρ`, and `0` otherwise. -/
def Sg {N n : ℕ} (ρ : Perm (Fin n)) : Matrix (Col N n) (Col N n) (Poly N) :=
  rowOp (fun _ => True) (fun f => f ∘ ρ)

/-- Recolouring sheet `k`: the entry at `(f, g)` is `1` if `f k = a` and `g` is `f` with the
colour of `k` changed to `b`, and `0` otherwise. Equivalently `g k = b` and `f` is `g` with the
colour of `k` changed to `a`. -/
def Ek {N n : ℕ} (k : Fin n) (a b : Fin N) : Matrix (Col N n) (Col N n) (Poly N) :=
  rowOp (fun f => f k = a) (fun f => Function.update f k b)

/-- Recolouring one sheet from `b` to `a`: the entry at `(f, g)` is the number of sheets `k` with
`g k = b` such that `f` is `g` with the colour of `k` changed to `a`. -/
def Ea {N n : ℕ} (a b : Fin N) : Matrix (Col N n) (Col N n) (Poly N) :=
  ∑ k, Ek k a b

/-- The monomial `∏ₖ x_{f k}` of a colouring. -/
def mono {N n : ℕ} (f : Col N n) : Poly N :=
  ∏ k, X (f k)

/-- The diagonal matrix of the monomials of the colourings. -/
def Dg (N n : ℕ) : Matrix (Col N n) (Col N n) (Poly N) :=
  Matrix.diagonal mono

/-- The number of sheets of colour `a`, as a constant polynomial. -/
def cnt {N n : ℕ} (a : Fin N) (f : Col N n) : Poly N :=
  ∑ k, if f k = a then 1 else 0

/-! ## Permutation matrices -/

/-- `Sg` is multiplicative. -/
theorem Sg_mul {N n : ℕ} (ρ π : Perm (Fin n)) :
    (Sg ρ * Sg π : Matrix (Col N n) (Col N n) (Poly N)) = Sg (ρ * π) := by
  rw [Sg, Sg, Sg, rowOp_mul]
  exact rowOp_congr (fun _ => ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩) (fun _ _ => rfl)

/-- Conjugating a recolouring of sheet `k` by `ρ` gives the recolouring of sheet `ρ k`. -/
theorem Sg_mul_Ek {N n : ℕ} (ρ : Perm (Fin n)) (k : Fin n) (a b : Fin N) :
    (Sg ρ * Ek k a b : Matrix (Col N n) (Col N n) (Poly N)) = Ek (ρ k) a b * Sg ρ := by
  rw [Sg, Ek, Ek, rowOp_mul, rowOp_mul]
  refine rowOp_congr (fun f => ⟨fun h => ⟨h.2, trivial⟩, fun h => ⟨trivial, h.1⟩⟩)
    (fun f _ => ?_)
  rw [Function.update_comp_equiv, Equiv.symm_apply_apply]

/-- `Ea a b` commutes with the permutation matrices. -/
theorem Sg_mul_Ea {N n : ℕ} (ρ : Perm (Fin n)) (a b : Fin N) :
    (Sg ρ * Ea a b : Matrix (Col N n) (Col N n) (Poly N)) = Ea a b * Sg ρ :=
  calc (Sg ρ * Ea a b : Matrix (Col N n) (Col N n) (Poly N))
      = ∑ k, Sg ρ * Ek k a b := by rw [Ea, Finset.mul_sum]
    _ = ∑ k, Ek (ρ k) a b * Sg ρ := Finset.sum_congr rfl fun k _ => Sg_mul_Ek ρ k a b
    _ = ∑ k, Ek k a b * Sg ρ :=
        Equiv.sum_comp ρ fun k => (Ek k a b * Sg ρ : Matrix (Col N n) (Col N n) (Poly N))
    _ = Ea a b * Sg ρ := by rw [Ea, Finset.sum_mul]

/-! ## Recolouring one sheet -/

/-- For one sheet the recolourings multiply like matrix units. -/
theorem Ek_mul_same {N n : ℕ} (k : Fin n) (a b c : Fin N) :
    (Ek k a b * Ek k b c : Matrix (Col N n) (Col N n) (Poly N)) = Ek k a c := by
  rw [Ek, Ek, Ek, rowOp_mul]
  exact rowOp_congr (fun f => ⟨fun h => h.1, fun h => ⟨h, Function.update_self k b f⟩⟩)
    (fun f _ => Function.update_idem (a := k) b c f)

/-- Recolourings of different sheets commute. -/
theorem Ek_comm {N n : ℕ} {k l : Fin n} (hkl : k ≠ l) (a b c d : Fin N) :
    (Ek k a b * Ek l c d : Matrix (Col N n) (Col N n) (Poly N)) = Ek l c d * Ek k a b := by
  rw [Ek, Ek, rowOp_mul, rowOp_mul]
  refine rowOp_congr (fun f => ?_) (fun f _ => ?_)
  · rw [Function.update_of_ne hkl.symm, Function.update_of_ne hkl]
    exact and_comm
  · exact Function.update_comm hkl b d f

/-- `Ek k a a` is diagonal: it keeps the colourings with `f k = a` and kills the others. -/
theorem Ek_same {N n : ℕ} (k : Fin n) (a : Fin N) :
    (Ek k a a : Matrix (Col N n) (Col N n) (Poly N)) =
      Matrix.diagonal fun f => if f k = a then 1 else 0 := by
  ext f g : 1
  rw [Ek, rowOp_apply, Matrix.diagonal_apply]
  by_cases h : f k = a
  · have hu : Function.update f k a = f := by rw [← h, Function.update_eq_self]
    rw [hu]
    by_cases hg : f = g
    · have h1 : f k = a ∧ g = f := ⟨h, hg.symm⟩
      rw [ite_eq_left h1, ite_eq_left hg, ite_eq_left h]
    · have h1 : ¬(f k = a ∧ g = f) := fun h' => hg h'.2.symm
      rw [ite_eq_right h1, ite_eq_right hg]
  · have h1 : ¬(f k = a ∧ g = Function.update f k a) := fun h' => h h'.1
    rw [ite_eq_right h1]
    by_cases hg : f = g
    · rw [ite_eq_left hg, ite_eq_right h]
    · rw [ite_eq_right hg]

/-- The diagonal recolourings of one sheet add up to the identity. -/
theorem sum_Ek_same {N n : ℕ} (k : Fin n) :
    ∑ a : Fin N, (Ek k a a : Matrix (Col N n) (Col N n) (Poly N)) = 1 := by
  ext f g : 1
  rw [Matrix.sum_apply, Finset.sum_eq_single (f k)]
  · rw [Ek, rowOp_apply, Function.update_eq_self, Matrix.one_apply]
    by_cases h : f = g
    · have h1 : f k = f k ∧ g = f := ⟨rfl, h.symm⟩
      rw [ite_eq_left h1, ite_eq_left h]
    · have h1 : ¬(f k = f k ∧ g = f) := fun h' => h h'.2.symm
      rw [ite_eq_right h1, ite_eq_right h]
  · intro a _ ha
    have h1 : ¬(f k = a ∧ g = Function.update f k a) := fun h' => ha h'.1.symm
    rw [Ek, rowOp_apply, ite_eq_right h1]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- For two different sheets, exchanging their colours is the permutation matrix of the
transposition. -/
theorem sum_Ek_mul_Ek {N n : ℕ} {k l : Fin n} (hkl : k ≠ l) :
    ∑ a : Fin N, ∑ b : Fin N, (Ek k a b * Ek l b a : Matrix (Col N n) (Col N n) (Poly N)) =
      Sg (Equiv.swap k l) := by
  ext f g : 1
  rw [Matrix.sum_apply, Finset.sum_eq_single (f k)]
  · rw [Matrix.sum_apply, Finset.sum_eq_single (f l)]
    · have hu : Function.update (Function.update f k (f l)) l (f k) = f ∘ Equiv.swap k l :=
        (Equiv.comp_swap_eq_update l k f).symm.trans (by rw [Equiv.swap_comm])
      rw [Ek, Ek, rowOp_mul, rowOp_apply, Sg, rowOp_apply, hu, Function.update_of_ne hkl.symm]
      by_cases hg : g = f ∘ Equiv.swap k l
      · have h1 : (f k = f k ∧ f l = f l) ∧ g = f ∘ Equiv.swap k l := ⟨⟨rfl, rfl⟩, hg⟩
        have h2 : True ∧ g = f ∘ Equiv.swap k l := ⟨trivial, hg⟩
        rw [ite_eq_left h1, ite_eq_left h2]
      · have h1 : ¬((f k = f k ∧ f l = f l) ∧ g = f ∘ Equiv.swap k l) := fun h => hg h.2
        have h2 : ¬(True ∧ g = f ∘ Equiv.swap k l) := fun h => hg h.2
        rw [ite_eq_right h1, ite_eq_right h2]
    · intro b _ hb
      have h1 : ¬((f k = f k ∧ Function.update f k b l = b) ∧
          g = Function.update (Function.update f k b) l (f k)) := by
        intro h
        have h2 : Function.update f k b l = b := h.1.2
        rw [Function.update_of_ne hkl.symm] at h2
        exact hb h2.symm
      rw [Ek, Ek, rowOp_mul, rowOp_apply, ite_eq_right h1]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    have h1 : ¬((f k = a ∧ Function.update f k b l = b) ∧
        g = Function.update (Function.update f k b) l a) := fun h => ha h.1.1.symm
    rw [Ek, Ek, rowOp_mul, rowOp_apply, ite_eq_right h1]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ## Recolouring any sheet -/

/-- `Ea a a` is the diagonal matrix of the number of sheets of colour `a`. -/
theorem Ea_same {N n : ℕ} (a : Fin N) :
    (Ea a a : Matrix (Col N n) (Col N n) (Poly N)) = Matrix.diagonal (cnt a) := by
  ext f g : 1
  rw [Ea, Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hg : f = g
  · rw [ite_eq_left hg, cnt]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Ek_same, Matrix.diagonal_apply, ite_eq_left hg]
  · rw [ite_eq_right hg]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Ek_same, Matrix.diagonal_apply, ite_eq_right hg]

/-- The commutator of `Ea a b` and `Ea b a`. -/
theorem Ea_comm {N n : ℕ} (a b : Fin N) :
    (Ea a b * Ea b a - Ea b a * Ea a b : Matrix (Col N n) (Col N n) (Poly N)) =
      Ea a a - Ea b b := by
  have h1 : (Ea a b * Ea b a : Matrix (Col N n) (Col N n) (Poly N)) =
      ∑ k, ∑ l, Ek k a b * Ek l b a := by
    rw [Ea, Ea, Finset.sum_mul_sum]
  have h2 : (Ea b a * Ea a b : Matrix (Col N n) (Col N n) (Poly N)) =
      ∑ k, ∑ l, Ek l b a * Ek k a b := by
    rw [Ea, Ea, Finset.sum_mul_sum, Finset.sum_comm]
  have h3 : (Ea a a - Ea b b : Matrix (Col N n) (Col N n) (Poly N)) =
      ∑ k, (Ek k a a - Ek k b b) := by
    rw [Ea, Ea, Finset.sum_sub_distrib]
  rw [h1, h2, h3, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
  · rw [Ek_mul_same, Ek_mul_same]
  · intro l _ hl
    rw [Ek_comm hl.symm, sub_self]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ## The monomials -/

/-- Changing the colour of sheet `k` from `f k` to `b` trades a factor `x_{f k}` for `x_b`. -/
theorem mono_update {N n : ℕ} (f : Col N n) (k : Fin n) (b : Fin N) :
    mono (Function.update f k b) * X (f k) = mono f * X b := by
  have h1 : mono (Function.update f k b) =
      X (Function.update f k b k) * ∏ j ∈ univ.erase k, (X (Function.update f k b j) : Poly N) :=
    (Finset.mul_prod_erase univ (fun j => (X (Function.update f k b j) : Poly N))
      (Finset.mem_univ k)).symm
  have h2 : mono f = X (f k) * ∏ j ∈ univ.erase k, (X (f j) : Poly N) :=
    (Finset.mul_prod_erase univ (fun j => (X (f j) : Poly N)) (Finset.mem_univ k)).symm
  have h3 : ∏ j ∈ univ.erase k, (X (Function.update f k b j) : Poly N) =
      ∏ j ∈ univ.erase k, (X (f j) : Poly N) :=
    Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h1, h2, h3, Function.update_self]
  ring

/-- Recolouring sheet `k` from `b` to `a` and the monomials. -/
theorem Dg_mul_Ek {N n : ℕ} (k : Fin n) (a b : Fin N) :
    (X b : Poly N) • (Dg N n * Ek k a b) = (X a : Poly N) • (Ek k a b * Dg N n) := by
  ext f g : 1
  rw [Matrix.smul_apply, Matrix.smul_apply, Dg, Matrix.diagonal_mul, Matrix.mul_diagonal, Ek,
    rowOp_apply, smul_eq_mul, smul_eq_mul]
  by_cases h : f k = a ∧ g = Function.update f k b
  · rw [ite_eq_left h, mul_one, one_mul, h.2, ← h.1, mul_comm (X b) (mono f),
      mul_comm (X (f k)) (mono (Function.update f k b))]
    exact (mono_update f k b).symm
  · rw [ite_eq_right h, mul_zero, zero_mul, mul_zero, mul_zero]

/-- Recolouring a sheet from `b` to `a` and the monomials:
`x_b • (Dg * Ea a b) = x_a • (Ea a b * Dg)`. -/
theorem Dg_mul_Ea {N n : ℕ} (a b : Fin N) :
    (X b : Poly N) • (Dg N n * Ea a b) = (X a : Poly N) • (Ea a b * Dg N n) := by
  rw [Ea, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => Dg_mul_Ek k a b

end
end Theory.EuclideanWord.Hurwitz.CutJoinProof
