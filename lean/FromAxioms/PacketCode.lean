import FromAxioms.Thermal
import FromAxioms.TraceDistance

/-!
# Coherent encoders and small radiation marginals

A column of the encoder is a superposition of classical words. If the
unobserved coordinates identify both the column and the summand, the
partial trace kills every cross term, including coherences in the input.
What remains is the classical distribution on the observed coordinates.
-/

namespace FromAxioms.PacketCode
open Matrix FromAxioms.Composite
open scoped ComplexOrder
noncomputable section

variable {I U B : Type} [Fintype U] [DecidableEq B] {n : ℕ}
variable (word : I → U → Fin n → B) (p : U → ℝ)

/-- The auxiliary index is summed coherently. No record of it is kept. -/
def encoder : Matrix (Fin n → B) I ℂ :=
  Matrix.of fun x a => ∑ u, if word a u = x then (Real.sqrt (p u) : ℂ) else 0

def split (s : Finset (Fin n)) :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ s) (fun _ => B)

abbrev View (s : Finset (Fin n)) (B : Type) := ↥s → B

def marginal [Fintype B] (s : Finset (Fin n)) (ρ : Matrix (Fin n → B) (Fin n → B) ℂ) :
    Matrix (View s B) (View s B) ℂ :=
  ptraceB (ρ.submatrix (split (B := B) s).symm (split (B := B) s).symm)

/-- A classical decoder on the discarded packets. -/
def Recovers (s : Finset (Fin n)) : Prop :=
  ∀ a b u v, (∀ i, i ∉ s → word a u i = word b v i) → a = b ∧ u = v

variable [Fintype B] [Fintype I] [DecidableEq I]

omit [Fintype U] in
private theorem root_sq (hp : ∀ u, 0 ≤ p u) (u : U) :
    (Real.sqrt (p u) : ℂ) * (Real.sqrt (p u) : ℂ) = (p u : ℂ) := by
  rw [← sq, ← Complex.ofReal_pow, Real.sq_sqrt (hp u)]

omit [Fintype I] in
theorem isometry (h : Recovers word ∅) (hp : ∀ u, 0 ≤ p u) (ht : ∑ u, p u = 1) :
    (encoder word p)ᴴ * encoder word p = 1 := by
  classical
  have he (a b : I) (u v : U) : word a u = word b v ↔ a = b ∧ u = v :=
    ⟨fun e => h a b u v fun i _ => congrFun e i, by rintro ⟨rfl,rfl⟩; rfl⟩
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, encoder, of_apply, star_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  by_cases e : a = b
  · subst b
    simp [apply_ite star, ite_mul, he, root_sq p hp, ← Complex.ofReal_sum, ht]
  · simp [apply_ite star, ite_mul, he, e, Ne.symm e, one_apply]

/-- The distribution of the visible symbols, for one column. -/
def law (s : Finset (Fin n)) (a : I) (x : View s B) : ℝ :=
  ∑ u, if (fun i : ↥s => word a u i) = x then p u else 0

omit [Fintype I] in
private theorem overlap (s : Finset (Fin n)) (h : Recovers word s)
    (hp : ∀ u, 0 ≤ p u) (x y : View s B) (a b : I) :
    let f := (split (B := B) s).symm
    ∑ z, encoder word p (f (x,z)) a * star (encoder word p (f (y,z)) b) =
      if a = b ∧ x = y then (law word p s a x : ℂ) else 0 := by
  classical
  let e := split (B := B) s
  have he (u v : U) : (e (word b v)).2 = (e (word a u)).2 ↔ b = a ∧ v = u := by
    refine ⟨fun eq => h b a v u fun i hi => congrFun eq ⟨i,hi⟩, ?_⟩
    rintro ⟨rfl,rfl⟩
    rfl
  have action' (g : ({i // i ∉ s} → B) → ℂ) :
      ∑ z, encoder word p (e.symm (x,z)) a * g z =
        ∑ u, if (e (word a u)).1 = x then (Real.sqrt (p u) : ℂ) * g (e (word a u)).2
          else 0 := by
    simp only [encoder, of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hx : (e (word a u)).1 = x <;> simp [e.eq_symm_apply, Prod.ext_iff, hx, ite_mul]
  dsimp only
  rw [action' (fun z => star (encoder word p (e.symm (y,z)) b))]
  have pair (u v : U) :
      word b v = e.symm (y, (e (word a u)).2) ↔
        (e (word b v)).1 = y ∧ (b = a ∧ v = u) := by
    rw [e.eq_symm_apply, Prod.ext_iff, he]
  by_cases hab : b = a
  · subst b
    have hit (u : U) : encoder word p (e.symm (y, (e (word a u)).2)) a =
        if (e (word a u)).1 = y then (Real.sqrt (p u) : ℂ) else 0 := by
      rw [encoder, of_apply, Fintype.sum_eq_single u]
      · simp [pair]
      · intro v hv
        simp [pair, hv]
    by_cases hxy : x = y
    · subst y
      rw [if_pos ⟨rfl,rfl⟩, law, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      change (if (e (word a u)).1 = x then _ else _) =
        ((if (e (word a u)).1 = x then p u else 0 : ℝ) : ℂ)
      by_cases hux : (e (word a u)).1 = x <;>
        simp [hit, hux, root_sq p hp]
    · rw [if_neg (fun h => hxy h.2)]
      refine Finset.sum_eq_zero fun u _ => ?_
      split
      · next hu =>
          have hne : (e (word a u)).1 ≠ y := hu ▸ hxy
          simp [hit, hne]
      · rfl
  · simp [encoder, pair, hab, Ne.symm hab]

/-- The input may be mixed and need not be diagonal in the encoding basis. -/
theorem reduction (s : Finset (Fin n)) (h : Recovers word s)
    (hp : ∀ u, 0 ≤ p u) (q : View s B → ℝ) (hq : ∀ a, law word p s a = q)
    (ρ : Matrix I I ℂ) (ht : ρ.trace = 1) :
    marginal s (encoder word p * ρ * (encoder word p)ᴴ) = diagonal (fun x => (q x : ℂ)) := by
  classical
  ext x y
  simp only [marginal, ptraceB_apply, submatrix_apply, Matrix.mul_apply,
    conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have H := overlap word p s h hp x y
  conv_lhs =>
    arg 2; ext b
    rw [Finset.sum_comm]
  simp only [mul_right_comm _ (ρ _ _), ← Finset.sum_mul]
  dsimp only at H
  simp only [H, hq]
  by_cases e : x = y
  · subst y
    simp [ite_mul, ← Finset.mul_sum, show ∑ i, ρ i i = 1 from ht]
  · simp [e]

end
end FromAxioms.PacketCode
